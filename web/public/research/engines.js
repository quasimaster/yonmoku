// AI モデルの登録簿。
//
// 研究用 GUI は「バックエンド」と「モデル」の 2 段で AI を扱う。
//   バックエンド … 実際に探索を走らせるもの(いまは WASM 版の 1 つだけ)
//   モデル       … バックエンドが持つ (探索エンジン, 重み) の組。UI で選ぶ単位
// モデルは `<バックエンド id>:<バックエンド内のキー>` という文字列で識別する(例: "wasm:3")。
// 棋譜の解析結果や設定にもこのキーが保存される。
//
// ---- 将来モデルを足すとき ----
// 1. 既存の WASM に重みを足すだけなら、code/web/engine_api2.cpp の MODELS[] に 1 行足し、MODEL_BY_STRENGTH に強さの順で入れて
//    web/build.ps1 で再ビルドすればよい。ここは触らなくても自動でモデル一覧に出る。
// 2. まったく別の AI(別の WASM、ONNX の NN、サーバ上のエンジンなど)を使うときは、
//    下の Backend インターフェースを満たすクラスを書いて BACKENDS に 1 行足す。
//
// Backend インターフェース
//   id: string, label: string
//   async init(): {
//     models:   [{ key, label, engine, weights, available, isDefault }],
//     profiles: [{ index, name, rows:[[turn, ply], ...], isDefault }],   // 対局用の読み手数プリセット
//     limits:   { schedMaxRows, schedMaxPly, schedMinPly, anaMaxK, anaMaxPly },
//   }
//   analyze(moves, modelKey, opts, { onIter, onEnd }): { stop() }
//       opts = { startPly, maxPly, topK, freshTt, deadlineMs, pv }   pv = 読み筋を求める候補手の数
//       onIter({ ply, complete, forced, rootMoves, tied, ms, nodes, pvMs, moves:[{ sq, scoreFirst, winRateFirst, isSolved, pv? }] })
//         pv = その候補手から始まる読み筋(マス番号の列。opts.pvInline のときだけ iter に入る)
//       onPv({ ply, lines:[[sq...], ...], ms })   別スレッドで求めた読み筋(lines[i] が moves[i] の読み筋)
//       onEnd(reason)
//   bestMove(moves, modelKey, { schedule, aiIsFirst, onHandle }): Promise<{ ok, sq, scoreFirst, winRateFirst, mate, ms, nodes, ply }>
//       onHandle({ stop() }) を同期的に呼ぶ。stop() すると { ok:false, reason:'cancelled' } で即座に解決する
//   どちらの stop() も「すぐに止まる」ことを保証すること(UI は止まるのを待たずに次の要求を出す)。
//
// 評価値はすべて「先手(白)から見た値」。|scoreFirst| >= 1e8 は勝敗を読み切った値として扱う。

export const SOLVED = 1e8;

// ---- WASM バックエンド ----
// WASM の探索は同期実行で Worker を丸ごとブロックするため、Worker 内の停止は「反復の合間」にしか効かない。
// 深い反復は数分かかることもあるので、停止を頼んでも KILL_MS 以内に終わらなければ
// Worker ごと作り直す(置換表は失われるが、局面移動や中止が待たされない)。
// 作り直す時点でまだ答えの返っていない要求(キャンセルされていないもの)は新しい Worker に送り直す。
const KILL_MS = 300;

class WasmBackend {
  constructor() {
    this.id = 'wasm';
    this.label = '立体四目 WASM エンジン';
    this.worker = null;
    this.seq = 0;
    this.pending = new Map();   // id → { kind, msg, cancelled, onIter, onEnd, resolve }
    this.ready = false;
    this.restarts = 0;
  }

  spawn() {
    return new Promise((resolve, reject) => {
      const w = new Worker(new URL('./engine-worker.js', import.meta.url), { type: 'module' });
      this.worker = w;
      this.ready = false;
      w.onerror = (e) => reject(new Error(e.message || 'エンジンの読み込みに失敗しました'));
      w.onmessage = (e) => {
        if (w !== this.worker) return;   // 捨てた Worker からの遅れた返事
        const m = e.data;
        if (m.type === 'ready') {
          this.ready = true;
          for (const h of this.pending.values()) if (!h.cancelled) w.postMessage(h.msg);
          resolve(m);
          return;
        }
        if (m.type === 'error' && m.id === undefined && !this.ready) { reject(new Error(m.message)); return; }
        this.dispatch(m);
      };
      w.postMessage({ type: 'init' });
    });
  }

  async init() {
    const m = await this.spawn();
    return {
      models: m.models.map((x) => ({
        key: String(x.index),
        label: `${x.engine} / ${x.weights}`,
        engine: x.engine,
        weights: x.weights,
        available: x.available,
        isDefault: x.isDefault,
      })),
      profiles: m.profiles,
      limits: m.limits,
    };
  }

  restart() {
    this.restarts++;
    this.worker.terminate();
    for (const [id, h] of this.pending) {
      if (!h.cancelled) continue;
      this.pending.delete(id);
      this.finish(h, 'stopped');
    }
    this.spawn().catch((e) => console.error('engine restart failed', e));
  }

  finish(h, reason, payload) {
    if (h.kind === 'analyze') h.onEnd && h.onEnd(reason);
    else h.resolve && h.resolve(payload || { ok: false, reason });
  }

  send(id, h) {
    this.pending.set(id, h);
    if (this.ready) this.worker.postMessage(h.msg);   // 準備中なら ready 受信時にまとめて送る
  }

  cancel(id) {
    const h = this.pending.get(id);
    if (!h || h.cancelled) return;
    h.cancelled = true;
    if (h.kind !== 'analyze') {   // bestmove / pv: 呼び出し側はすぐに続きへ進めるよう、即座に返す
      this.pending.delete(id);
      h.resolve({ ok: false, reason: 'cancelled' });
      // ただし Worker はまだ考えているので、後続が詰まらないように作り直す
      if (this.ready) this.restart();
      return;
    }
    if (this.ready) this.worker.postMessage({ type: 'stop', id });
    setTimeout(() => {
      const still = this.pending.get(id);
      if (still && still.cancelled) this.restart();
    }, KILL_MS);
  }

  dispatch(m) {
    const h = this.pending.get(m.id);
    if (!h) return;
    switch (m.type) {
      case 'iter':
        if (!h.cancelled) h.onIter && h.onIter(m);
        break;
      case 'end':
        this.pending.delete(m.id);
        h.onEnd && h.onEnd(h.cancelled && m.reason === 'replaced' ? 'stopped' : m.reason);
        break;
      case 'bestmove':
      case 'pv':
        this.pending.delete(m.id);
        h.resolve && h.resolve(m);
        break;
      case 'error':
        this.pending.delete(m.id);
        this.finish(h, 'error:' + m.message, { ok: false, reason: m.message });
        break;
      default:
        break;
    }
  }

  // 読み筋(engine-worker.js の readPv)の求め方は 2 通り。
  //   pvInline = true  … 同じ Worker で root 探索の直後に求める(棋譜解析向け。1 局面ずつなので影響が小さい)
  //   pvInline = false … 別の Worker(別スレッド)で並行して求める(検討向け)。
  //     同じ Worker で求めると root の解析セッション(手の並び・killer/history)が切れ、次の深さの
  //     root 探索まで遅くなる(実測で 12 手読みまでの合計が約 2 倍)。別スレッドなら本体の速さは変わらず、
  //     読み筋は各深さの結果の少しあとに onPv で届く。
  //     読み筋 Worker が前の深さの読み筋を計算中なら、最新の深さの要求だけを 1 つ待たせる(古い要求は捨てる)。
  analyze(moves, key, opts, handlers) {
    const id = ++this.seq;
    const aux = opts.pv > 0 && !opts.pvInline;
    if (this.pvJob) this.pvJob.cancel();   // 前の検討の読み筋はもう要らない
    const st = { busy: null, next: null, dead: false };
    if (aux) {
      this.pvJob = { cancel: () => { st.dead = true; st.next = null; if (st.busy) st.busy.stop(); } };
    }
    const startPv = async (req) => {
      const helper = await this.helper();
      if (st.dead) return;
      st.busy = helper.pv(moves, key, req.cands, req.ply, opts.deadlineMs || 0);
      const r = await st.busy.promise;
      st.busy = null;
      if (!st.dead && r.ok) handlers.onPv && handlers.onPv({ ply: req.ply, lines: r.lines, ms: r.ms });
      if (st.next && !st.dead) { const n = st.next; st.next = null; startPv(n); }
    };
    const onIter = (m) => {
      handlers.onIter && handlers.onIter(m);
      if (!aux || st.dead || !m.complete || !m.moves.length) return;
      const req = { ply: m.ply, cands: m.moves.slice(0, opts.pv).map((c) => c.sq) };
      if (st.busy) st.next = req;
      else startPv(req);
    };
    this.send(id, {
      kind: 'analyze', cancelled: false, ...handlers, onIter,
      msg: {
        type: 'analyze', id, moves, model: Number(key),
        startPly: opts.startPly, maxPly: opts.maxPly || 0, topK: opts.topK,
        freshTt: !!opts.freshTt, deadlineMs: opts.deadlineMs || 0, pv: aux ? 0 : opts.pv || 0,
      },
    });
    return { stop: () => this.cancel(id) };
  }

  // 読み筋専用の 2 つめのエンジン(初めて必要になったときに起動する)
  helper() {
    if (!this.helperP) {
      const h = new WasmBackend();
      this.helperP = h.spawn().then(() => h);
    }
    return this.helperP;
  }

  // 候補手それぞれの読み筋を求める。{ promise, stop }
  pv(moves, key, cands, n, deadlineMs) {
    const id = ++this.seq;
    const promise = new Promise((resolve) => {
      this.send(id, {
        kind: 'pv', cancelled: false, resolve,
        msg: { type: 'pv', id, moves, model: Number(key), cands, n, deadlineMs },
      });
    });
    return { promise, stop: () => this.cancel(id) };
  }

  bestMove(moves, key, opts) {
    const id = ++this.seq;
    const p = new Promise((resolve) => {
      this.send(id, {
        kind: 'bestmove', cancelled: false, resolve,
        msg: { type: 'bestmove', id, moves, model: Number(key), schedule: opts.schedule, aiIsFirst: !!opts.aiIsFirst },
      });
    });
    if (opts.onHandle) opts.onHandle({ stop: () => this.cancel(id) });
    return p;
  }
}

// ---- 登録簿 ----
// 新しいバックエンドはここに足す。create() は UI 起動時に 1 回だけ呼ばれる。
export const BACKENDS = [
  { id: 'wasm', create: () => new WasmBackend() },
];

// すべてのバックエンドを起動し、モデル一覧をまとめて返す。
export class EngineHub {
  constructor() {
    this.backends = new Map();
    this.models = [];     // [{ id:"wasm:0", backend, label, engine, weights, available, isDefault }]
    this.profiles = [];   // 対局用の読み手数プリセット(最初のバックエンドのものを使う)
    this.limits = null;
  }

  async init() {
    for (const def of BACKENDS) {
      const b = def.create();
      try {
        const info = await b.init();
        this.backends.set(b.id, b);
        for (const m of info.models) {
          this.models.push({ ...m, id: `${b.id}:${m.key}`, backend: b.id, backendLabel: b.label });
        }
        if (!this.limits) { this.limits = info.limits; this.profiles = info.profiles; }
      } catch (err) {
        console.error(`backend ${def.id} failed`, err);
        if (BACKENDS.length === 1) throw err;
      }
    }
    if (!this.models.length) throw new Error('使えるモデルがありません');
  }

  defaultModelId() {
    const d = this.models.find((m) => m.isDefault && m.available) || this.models.find((m) => m.available);
    return d.id;
  }

  model(id) { return this.models.find((m) => m.id === id) || null; }

  resolve(id) {
    const m = this.model(id) || this.model(this.defaultModelId());
    return { backend: this.backends.get(m.backend), key: m.key, model: m };
  }

  analyze(moves, modelId, opts, handlers) {
    const r = this.resolve(modelId);
    return r.backend.analyze(moves, r.key, opts, handlers);
  }

  bestMove(moves, modelId, opts) {
    const r = this.resolve(modelId);
    return r.backend.bestMove(moves, r.key, opts);
  }
}
