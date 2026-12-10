@echo off
rem JAF editor for Rance 10 - starts the local server and opens the page.
cd /d "%~dp0"
set PY=python
if exist "%USERPROFILE%\miniconda3\python.exe" set PY="%USERPROFILE%\miniconda3\python.exe"
start "" http://127.0.0.1:8790/
%PY% server.py 8790
pause
