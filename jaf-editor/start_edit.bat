@echo off
rem JAF editor for Rance 10 (Route B Edit Mode - JAF_EDITOR_WRITE=1).
cd /d "%~dp0"
set JAF_EDITOR_WRITE=1
set PY=python
if exist "%USERPROFILE%\miniconda3\python.exe" set PY="%USERPROFILE%\miniconda3\python.exe"
start "" http://127.0.0.1:8790/
%PY% server.py 8790
pause
