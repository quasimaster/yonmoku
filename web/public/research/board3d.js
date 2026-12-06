// 研究盤の 3D 表示。既存の 3D 対局版(web/main.js)のシーン構成・落下アニメ・列の当たり判定を流用している。
// 盤の状態は持たず、app.js から update(state) で毎回まるごと受け取る。
//
// 座標系: 盤の (x, y, z) → world (x-1.5, z-1.5, 1.5-y)   ※盤の z が高さ(重力方向)。y は奥向き
// 色: cells[sq] = 1 先手(白) / 2 後手(黒)
import * as THREE from 'three';
import { OrbitControls } from 'three/addons/controls/OrbitControls.js';

const SIZE = 4;
const sqX = (sq) => sq % 4;
const sqY = (sq) => Math.floor(sq / 4) % 4;
const sqZ = (sq) => Math.floor(sq / 16);
// 盤の y は奥向き(world の -Z)に取る。既定の視点で手前左が (1,1) になり、2D 盤(左下が (1,1))と同じ向きに見える
const cellPos = (x, y, z) => new THREE.Vector3(x - 1.5, z - 1.5, 1.5 - y);

const CAND_COLORS = [0xd4a017, 0x8f99a6, 0xb06b35, 0x6e7781, 0x6e7781];
const STORED_COLOR = 0x2c8a4b;   // 棋譜に記録済みの候補(直前手の青いリングと区別する)

export function createBoard3D(container, { onColumnClick } = {}) {
  const canvas = document.createElement('canvas');
  canvas.className = 'board3d-canvas';
  container.appendChild(canvas);

  const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, preserveDrawingBuffer: true });
  renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
  renderer.shadowMap.enabled = true;
  renderer.shadowMap.type = THREE.PCFSoftShadowMap;

  const scene = new THREE.Scene();
  scene.background = new THREE.Color(0xf3efe6);

  const camera = new THREE.PerspectiveCamera(34, 1, 0.1, 100);
  // 正面やや右上から見る。x が左→右、y が手前→奥に並び、(1,1) が手前左(画面の左下)に来る(2D 盤と同じ向き)
  const CAM_HOME = new THREE.Vector3(2.4, 6.4, 10.4);
  camera.position.copy(CAM_HOME);

  const controls = new OrbitControls(camera, renderer.domElement);
  controls.enableDamping = true;
  controls.dampingFactor = 0.08;
  controls.minDistance = 7.0;
  controls.maxDistance = 26;
  controls.minPolarAngle = 0.18;
  controls.maxPolarAngle = Math.PI * 0.49;
  controls.target.set(0, -0.25, 0);

  scene.add(new THREE.HemisphereLight(0xffffff, 0x8a7a60, 1.25));
  const key = new THREE.DirectionalLight(0xffffff, 1.9);
  key.position.set(6, 10, 5);
  key.castShadow = true;
  key.shadow.mapSize.set(1024, 1024);
  key.shadow.camera.left = -6; key.shadow.camera.right = 6;
  key.shadow.camera.top = 6; key.shadow.camera.bottom = -6;
  scene.add(key);
  const rim = new THREE.DirectionalLight(0xfff1d6, 0.6);
  rim.position.set(-7, 3, -6);
  scene.add(rim);

  // ===== 盤(木目調の台 + 支柱 16 本)=====
  const base = new THREE.Mesh(
    new THREE.BoxGeometry(4.6, 0.3, 4.6),
    new THREE.MeshStandardMaterial({ color: 0xc8a165, roughness: 0.8, metalness: 0.05 }),
  );
  base.position.y = -2.16;
  base.receiveShadow = true;
  scene.add(base);
  const grid = new THREE.GridHelper(4, 4, 0x8d6a37, 0x8d6a37);
  grid.position.y = -2.0;
  scene.add(grid);

  const rodGeo = new THREE.CylinderGeometry(0.052, 0.052, 4.0, 12);
  const rodMat = new THREE.MeshStandardMaterial({ color: 0x8d6a37, roughness: 0.6, metalness: 0.1 });
  const rodMatHi = new THREE.MeshStandardMaterial({ color: 0x2a6fdb, roughness: 0.35, metalness: 0.3, emissive: 0x123a7a });
  const hitGeo = new THREE.CylinderGeometry(0.46, 0.46, 4.2, 10);
  const hitMat = new THREE.MeshBasicMaterial({ visible: false });
  const rods = [];
  const hitboxes = [];
  for (let y = 0; y < SIZE; y++) for (let x = 0; x < SIZE; x++) {
    const rod = new THREE.Mesh(rodGeo, rodMat);
    rod.position.set(x - 1.5, 0, 1.5 - y);
    scene.add(rod);
    rods[x + y * SIZE] = rod;
    const hit = new THREE.Mesh(hitGeo, hitMat);
    hit.position.set(x - 1.5, 0, 1.5 - y);
    hit.userData = { x, y };
    scene.add(hit);
    hitboxes.push(hit);
  }

  // 座標ラベル(盤の手前と左に 1〜4)
  const label = (text, x, z) => {
    const c = document.createElement('canvas');
    c.width = 64; c.height = 64;
    const g = c.getContext('2d');
    g.fillStyle = '#5b4524';
    g.font = 'bold 40px sans-serif';
    g.textAlign = 'center'; g.textBaseline = 'middle';
    g.fillText(text, 32, 34);
    const s = new THREE.Sprite(new THREE.SpriteMaterial({ map: new THREE.CanvasTexture(c), depthWrite: false }));
    s.scale.set(0.42, 0.42, 1);
    s.position.set(x, -1.95, z);
    scene.add(s);
  };
  for (let i = 0; i < 4; i++) {
    label(`x${i + 1}`, i - 1.5, 2.6);
    label(`y${i + 1}`, -2.65, 1.5 - i);
  }

  // ===== 石 =====
  const STONE_R = 0.38;
  const stoneGeo = new THREE.SphereGeometry(STONE_R, 30, 22);
  const mk = (color, extra = {}) => new THREE.MeshStandardMaterial({ color, roughness: 0.3, metalness: 0.15, ...extra });
  const mat = {
    1: mk(0xf4f1ea),                              // 先手 = 白
    2: mk(0x26262a, { metalness: 0.35 }),          // 後手 = 黒
    x1: mk(0xf4f1ea, { transparent: true, opacity: 0.28, depthWrite: false }),
    x2: mk(0x26262a, { transparent: true, opacity: 0.28, depthWrite: false }),
    w1: mk(0xf4f1ea, { emissive: 0x2c8a4b, emissiveIntensity: 0.8 }),
    w2: mk(0x26262a, { emissive: 0x2c8a4b, emissiveIntensity: 0.8 }),
    // 読み筋のプレビュー用。白黒が分かる程度に半透明にして、実際の石と区別する
    p1: mk(0xf4f1ea, { transparent: true, opacity: 0.6, emissive: 0x2a6fdb, emissiveIntensity: 0.12 }),
    p2: mk(0x26262a, { transparent: true, opacity: 0.62, metalness: 0.35 }),
  };
  const stones = new Map();   // sq → mesh
  const stoneGroup = new THREE.Group();
  scene.add(stoneGroup);

  const ghost = new THREE.Mesh(stoneGeo, new THREE.MeshStandardMaterial({ color: 0x2a6fdb, transparent: true, opacity: 0.35, depthWrite: false }));
  ghost.visible = false;
  scene.add(ghost);

  const ringGeo = (r) => new THREE.TorusGeometry(r, 0.03, 10, 40);
  const lastRing = new THREE.Mesh(ringGeo(STONE_R + 0.1), new THREE.MeshBasicMaterial({ color: 0x2a6fdb }));
  lastRing.visible = false;
  scene.add(lastRing);
  const candRings = CAND_COLORS.map((c, i) => {
    const m = new THREE.Mesh(ringGeo(STONE_R + 0.16 - i * 0.012), new THREE.MeshBasicMaterial({ color: c, transparent: true, opacity: 0.95 }));
    m.visible = false;
    scene.add(m);
    return m;
  });
  // 決勝点(置けば 4 つ並ぶマス)の小さな印
  const reachGeo = new THREE.OctahedronGeometry(0.13);
  const reachMat = {
    1: new THREE.MeshStandardMaterial({ color: 0xffffff, emissive: 0x666666, transparent: true, opacity: 0.9 }),
    2: new THREE.MeshStandardMaterial({ color: 0x111111, transparent: true, opacity: 0.85 }),
  };
  const reachGroup = new THREE.Group();
  scene.add(reachGroup);

  // ===== 状態 =====
  let S = null;
  let xray = false;
  let hoverCol = -1;
  let pointerInside = false;
  let visible = true;
  const anims = [];

  function update(state) {
    const prevLast = S ? S.last : -1;
    S = state;
    const want = new Map();
    for (let sq = 0; sq < 64; sq++) if (state.cells[sq]) want.set(sq, state.cells[sq]);
    for (const [sq, mesh] of stones) {
      if (want.get(sq) !== mesh.userData.color) { stoneGroup.remove(mesh); stones.delete(sq); }
    }
    for (const [sq, color] of want) {
      if (stones.has(sq)) continue;
      const mesh = new THREE.Mesh(stoneGeo, mat[color]);
      mesh.castShadow = true;
      mesh.receiveShadow = true;
      const target = cellPos(sqX(sq), sqY(sq), sqZ(sq));
      mesh.position.copy(target);
      mesh.userData = { sq, color };
      stoneGroup.add(mesh);
      stones.set(sq, mesh);
      // 1 手進めたときだけ落下アニメーション(棋譜ジャンプでは出さない)
      if (sq === state.last && sq !== prevLast && state.animate) {
        mesh.position.y = 2.9;
        anims.push({ mesh, from: 2.9, to: target.y, t: 0, dur: 300 });
      }
    }
    applyMaterials();

    if (state.last >= 0) {
      lastRing.position.copy(cellPos(sqX(state.last), sqY(state.last), sqZ(state.last)));
      lastRing.visible = true;
    } else lastRing.visible = false;

    candRings.forEach((r, i) => {
      const c = state.cands[i];
      if (c === undefined || c < 0 || state.cells[c]) { r.visible = false; return; }
      r.position.copy(cellPos(sqX(c), sqY(c), sqZ(c)));
      r.material.color.setHex(state.candsStored ? STORED_COLOR : CAND_COLORS[i]);
      r.visible = true;
    });

    reachGroup.clear();
    for (const [color, set] of [[1, state.reachFirst], [2, state.reachSecond]]) {
      for (const sq of set) {
        const m = new THREE.Mesh(reachGeo, reachMat[color]);
        const p = cellPos(sqX(sq), sqY(sq), sqZ(sq));
        p.x += color === 1 ? -0.14 : 0.14;
        m.position.copy(p);
        reachGroup.add(m);
      }
    }
    refreshHover();
  }

  function applyMaterials() {
    if (!S) return;
    const win = new Set(S.winLine || []);
    for (const [sq, mesh] of stones) {
      const c = mesh.userData.color;
      // 読み筋のプレビュー中の石(pvSet)は半透明にして、実際の局面の石と区別する
      mesh.material = win.has(sq) ? mat[`w${c}`] : S.pvSet && S.pvSet.has(sq) ? mat[`p${c}`] : xray && sq !== S.last ? mat[`x${c}`] : mat[c];
    }
  }

  // ===== 入力(列の当たり判定)=====
  const raycaster = new THREE.Raycaster();
  const pointer = new THREE.Vector2();
  function updatePointer(ev) {
    const r = canvas.getBoundingClientRect();
    pointer.x = ((ev.clientX - r.left) / r.width) * 2 - 1;
    pointer.y = -((ev.clientY - r.top) / r.height) * 2 + 1;
    pointerInside = true;
  }
  function pickColumn() {
    if (!S || !S.canInput) return -1;
    raycaster.setFromCamera(pointer, camera);
    for (const h of raycaster.intersectObjects(hitboxes, false)) {
      const { x, y } = h.object.userData;
      if (S.landing[x + y * SIZE] >= 0) return x + y * SIZE;
    }
    return -1;
  }
  function setHover(col) {
    if (col === hoverCol) return;
    if (hoverCol >= 0) rods[hoverCol].material = rodMat;
    hoverCol = col;
    refreshHover();
  }
  function refreshHover() {
    if (hoverCol >= 0 && S && S.canInput && S.landing[hoverCol] >= 0) {
      rods[hoverCol].material = rodMatHi;
      ghost.position.copy(cellPos(hoverCol % SIZE, Math.floor(hoverCol / SIZE), S.landing[hoverCol]));
      ghost.material.color.setHex(S.firstToMove ? 0xf4f1ea : 0x26262a);
      ghost.visible = true;
    } else {
      ghost.visible = false;
    }
    canvas.style.cursor = hoverCol >= 0 ? 'pointer' : 'grab';
  }
  canvas.addEventListener('pointermove', updatePointer);
  canvas.addEventListener('pointerleave', () => { pointerInside = false; setHover(-1); });
  // ドラッグ(視点回転)とクリック(着手)を区別する
  let downAt = null;
  canvas.addEventListener('pointerdown', (ev) => { downAt = { x: ev.clientX, y: ev.clientY }; });
  canvas.addEventListener('pointerup', (ev) => {
    if (!downAt) return;
    const moved = Math.hypot(ev.clientX - downAt.x, ev.clientY - downAt.y);
    downAt = null;
    if (moved > 5) return;
    updatePointer(ev);
    const col = pickColumn();
    if (col >= 0 && onColumnClick) onColumnClick(col % SIZE, Math.floor(col / SIZE));
  });

  // ===== 描画ループ =====
  function resize() {
    const w = container.clientWidth, h = container.clientHeight;
    if (!w || !h) return;
    if (canvas.width === Math.floor(w * renderer.getPixelRatio()) && canvas.height === Math.floor(h * renderer.getPixelRatio())) return;
    renderer.setSize(w, h, false);
    camera.aspect = w / h;
    camera.updateProjectionMatrix();
  }
  let lastT = performance.now();
  function tick(now) {
    requestAnimationFrame(tick);
    const dt = now - lastT;
    lastT = now;
    if (!visible) return;
    resize();
    for (let i = anims.length - 1; i >= 0; i--) {
      const a = anims[i];
      a.t += dt;
      let k = Math.min(1, a.t / a.dur);
      k = 1 - Math.pow(1 - k, 3);
      let yv = a.from + (a.to - a.from) * k;
      if (a.t > a.dur * 0.82) yv += Math.sin(((a.t - a.dur * 0.82) / (a.dur * 0.18)) * Math.PI) * 0.07;
      a.mesh.position.y = yv;
      if (a.t >= a.dur) { a.mesh.position.y = a.to; anims.splice(i, 1); }
    }
    if (pointerInside) setHover(pickColumn());
    // リングは常にカメラへ向ける
    if (lastRing.visible) lastRing.quaternion.copy(camera.quaternion);
    for (const r of candRings) if (r.visible) r.quaternion.copy(camera.quaternion);
    controls.update();
    renderer.render(scene, camera);
  }
  requestAnimationFrame(tick);

  return {
    update,
    setVisible(on) { visible = on; if (on) lastT = performance.now(); },
    setXray(on) { xray = on; applyMaterials(); },
    resetCamera() { camera.position.copy(CAM_HOME); controls.target.set(0, -0.25, 0); controls.update(); },
    // 盤面反転: カメラを反対側へ回す(2D の 180° 回転に対応)
    setFlipped(on) {
      const p = CAM_HOME.clone();
      if (on) { p.x = -p.x; p.z = -p.z; }
      camera.position.copy(p);
      controls.target.set(0, -0.25, 0);
      controls.update();
    },
  };
}
