@echo off
chcp 65001 >nul
title DecValidador
where py >nul 2>nul
if %errorlevel%==0 (
  py "%~dp0decvalidador.py" %1
) else (
  python "%~dp0decvalidador.py" %1
)
if %errorlevel% neq 0 (
  echo.
  echo Nao consegui abrir. Instale o Python em https://www.python.org/downloads/
  echo marcando a opcao "Add python.exe to PATH", ou gere o .exe com o arquivo
  echo "Gerar DecValidador.exe.bat".
  pause
)
