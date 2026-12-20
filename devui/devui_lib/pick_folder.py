"""OS のフォルダ選択画面を 1 回だけ開き、選んだパスを標準出力に書く(settings.py が別プロセスで起動する)。"""
import sys
import tkinter
from tkinter import filedialog

root = tkinter.Tk()
root.withdraw()
root.attributes("-topmost", True)      # ブラウザの後ろに隠れないように
print(filedialog.askdirectory(parent=root, initialdir=sys.argv[1], mustexist=True, title="教師データのフォルダを選ぶ") or "")
root.destroy()
