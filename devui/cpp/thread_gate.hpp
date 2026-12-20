#pragma once
// ===== 時間帯別スレッド数の制御(devui/cpp/selfplay.cpp だけが使う)=====
//
// ワーカーは 1 局ごとに acquire() → 1 局打つ → release() を繰り返す。
//   acquire(): 「実行中の数 < 目標」になるまで待ってから実行中に入る。停止・仕事切れなら false。
//   release(): 実行中から抜ける。目標を超えていれば、次の acquire() で待機に入る
//              (= 減らすときは打ち終わった局のスレッドから順に止まる。打っている途中の局は捨てない)。
// 目標は監視スレッドが control.txt と現在時刻から決め、2 秒ごとに更新する。
//
// control.txt の書式(devui が書く):
//   default 12
//   slot 22:00 07:00 4      # 開始 <= 時刻 < 終了。終了 < 開始なら日付をまたぐ。0 = 一時停止
//   stop 0                  # 1 = 区切りで停止(新しい局を始めない)
#include <atomic>
#include <condition_variable>
#include <cstdio>
#include <ctime>
#include <fstream>
#include <mutex>
#include <sstream>
#include <string>
#include <vector>

struct ThreadSchedule
{
	int def = 1;
	struct Slot { int a, b, n; };   // 分(0..1439)。[a, b)
	std::vector<Slot> slots;
	bool stop = false;

	int target_at(int minute_of_day) const
	{
		for(const Slot& s : slots)
		{
			if(s.a < s.b ? (s.a <= minute_of_day && minute_of_day < s.b)
			             : (minute_of_day >= s.a || minute_of_day < s.b)) return s.n;
		}
		return def;
	}

	// control.txt を読む。読めない・書式が違うときは false(呼び出し側は前の設定を使い続ける)。
	static bool load(const std::string& path, int max_threads, ThreadSchedule& out, std::string* err)
	{
		std::ifstream ifs(path);
		if(!ifs) { if(err) *err = "control.txt を開けません"; return false; }
		ThreadSchedule r;
		bool has_def = false;
		std::string line;
		auto hm = [](const std::string& s, int& m) {
			int h = -1, mi = -1;
			if(sscanf(s.c_str(), "%d:%d", &h, &mi) != 2 || h < 0 || h > 23 || mi < 0 || mi > 59) return false;
			m = h * 60 + mi;
			return true;
		};
		while(getline(ifs, line))
		{
			const size_t c = line.find('#');
			if(c != std::string::npos) line.erase(c);
			std::istringstream is(line);
			std::string key;
			if(!(is >> key)) continue;
			if(key == "default")
			{
				if(!(is >> r.def) || r.def < 1 || r.def > max_threads) { if(err) *err = "default が不正"; return false; }
				has_def = true;
			}
			else if(key == "slot")
			{
				std::string a, b;
				Slot s;
				if(!(is >> a >> b >> s.n) || !hm(a, s.a) || !hm(b, s.b) || s.a == s.b || s.n < 0 || s.n > max_threads)
				{ if(err) *err = "slot が不正: " + line; return false; }
				r.slots.push_back(s);
			}
			else if(key == "stop")
			{
				int v = 0;
				if(!(is >> v)) { if(err) *err = "stop が不正"; return false; }
				r.stop = v != 0;
			}
			else { if(err) *err = "知らない行: " + line; return false; }
		}
		if(!has_def) { if(err) *err = "default がありません"; return false; }
		out = r;
		return true;
	}
};

struct ThreadGate
{
	std::mutex m;
	std::condition_variable cv;
	int active = 0;
	int target = 0;
	bool stop = false;
	bool exhausted = false;   // 打つ試合が残っていない

	bool acquire()
	{
		std::unique_lock<std::mutex> lk(m);
		cv.wait(lk, [&] { return stop || exhausted || active < target; });
		if(stop || exhausted) return false;
		active++;
		return true;
	}
	void release()
	{
		std::lock_guard<std::mutex> lk(m);
		active--;
		cv.notify_all();
	}
	void set(int t, bool s)
	{
		std::lock_guard<std::mutex> lk(m);
		target = t;
		stop = s;
		cv.notify_all();
	}
	void exhaust()
	{
		std::lock_guard<std::mutex> lk(m);
		exhausted = true;
		cv.notify_all();
	}
	int get_active()
	{
		std::lock_guard<std::mutex> lk(m);
		return active;
	}
};

inline int local_minute_of_day()
{
	const std::time_t t = std::time(nullptr);
	std::tm tmv{};
#ifdef _WIN32
	localtime_s(&tmv, &t);
#else
	localtime_r(&t, &tmv);
#endif
	return tmv.tm_hour * 60 + tmv.tm_min;
}

inline std::string local_time_str()
{
	const std::time_t t = std::time(nullptr);
	std::tm tmv{};
#ifdef _WIN32
	localtime_s(&tmv, &t);
#else
	localtime_r(&t, &tmv);
#endif
	char b[32];
	strftime(b, sizeof(b), "%Y-%m-%d %H:%M:%S", &tmv);
	return b;
}
