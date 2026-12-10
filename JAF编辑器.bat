@echo off
rem 一键启动兰斯10 JAF 编辑器（默认只读浏览模式，安全不修改游戏文件）。
rem 编辑器本体在 jaf-editor 文件夹里；关闭此窗口即停止本地服务。
setlocal
set "ED=%~dp0jaf-editor"
set "URL=http://127.0.0.1:8790/"

curl.exe -s -o nul --max-time 2 "%URL%" >nul 2>nul
if not errorlevel 1 (
  echo JAF 编辑器已经在运行，直接打开网页：%URL%
  if not defined JAF_NO_BROWSER start "" "%URL%"
  ping -n 3 127.0.0.1 >nul
  exit /b 0
)

set "PY="
if exist "%USERPROFILE%\miniconda3\python.exe" set "PY=%USERPROFILE%\miniconda3\python.exe"
if not defined PY (where python >nul 2>nul && set "PY=python")
if not defined PY (where py >nul 2>nul && set "PY=py")
if not defined PY (
  echo 没有找到 Python（需要 Python 3.10+），无法启动编辑器。
  pause
  exit /b 1
)
if not exist "%ED%\server.py" (
  echo 没有找到 %ED%\server.py
  pause
  exit /b 1
)

cd /d "%ED%"
title 兰斯10 JAF 编辑器 - 关闭此窗口即停止
echo 正在启动 JAF 编辑器：%URL%
echo 关闭这个窗口就会停止编辑器。
if not defined JAF_NO_BROWSER start "" /b powershell -NoProfile -WindowStyle Hidden -Command "for ($i = 0; $i -lt 120; $i++) { try { Invoke-WebRequest -UseBasicParsing '%URL%' -TimeoutSec 1 | Out-Null; Start-Process '%URL%'; break } catch { Start-Sleep -Milliseconds 500 } }"
"%PY%" server.py 8790
echo.
echo JAF 编辑器已停止。
pause
