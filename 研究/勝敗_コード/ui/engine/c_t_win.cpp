// c_t_win.cpp : Windows の文字コードまわり(windows.h は code/common.hpp と名前がぶつかるので別の翻訳単位にする)
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <shellapi.h>
#include <direct.h>
#include <string>
#include <vector>
using std::string; using std::wstring;
string u8(const wchar_t* w){ int n = WideCharToMultiByte(CP_UTF8, 0, w, -1, nullptr, 0, nullptr, nullptr); string s(n, 0); WideCharToMultiByte(CP_UTF8, 0, w, -1, &s[0], n, nullptr, nullptr); s.resize(n - 1); return s; }
wstring w16(const string& s){ int n = MultiByteToWideChar(CP_UTF8, 0, s.c_str(), -1, nullptr, 0); wstring w(n, 0); MultiByteToWideChar(CP_UTF8, 0, s.c_str(), -1, &w[0], n); w.resize(n - 1); return w; }
std::vector<string> args_u8(){ int argc; wchar_t** wv = CommandLineToArgvW(GetCommandLineW(), &argc); std::vector<string> a; for (int i = 0; i < argc; i++) a.push_back(u8(wv[i])); return a; }
string exe_dir_u8(){ wchar_t ex[4096]; GetModuleFileNameW(nullptr, ex, 4096); string d = u8(ex); d.resize(d.find_last_of("\\/")); return d; }
bool chdir_u8(const string& d){ return _wchdir(w16(d).c_str()) == 0; }
unsigned long my_pid(){ return GetCurrentProcessId(); }
