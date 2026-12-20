@echo off
chcp 65001 >nul
title Gerar DecValidador.exe
echo Instalando o PyInstaller (so na primeira vez)...
py -m pip install --upgrade pyinstaller
echo.
echo Gerando o programa DecValidador.exe...
py -m PyInstaller --onefile --windowed --name DecValidador "%~dp0decvalidador.py"
echo.
echo Pronto! O programa esta em: %~dp0dist\DecValidador.exe
echo Voce pode copiar esse .exe para a Area de Trabalho.
pause
