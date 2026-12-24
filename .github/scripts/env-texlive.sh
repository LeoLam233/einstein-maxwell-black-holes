#!/usr/bin/env bash
# Source in the isolated tool directory containing tree/usr.
set -euo pipefail
T=$(pwd -P)
export LD_LIBRARY_PATH="$T/tree/usr/lib/x86_64-linux-gnu"
export PATH="$T/tree/usr/bin:$PATH"
export TEXMFROOT="$T/tree/usr/share/texlive" TEXMFDEBIAN="$T/tree/usr/share/texmf"
export TEXMFDIST="$TEXMFROOT/texmf-dist" TEXMFHOME="$T/user"
export TEXMFCNF="$TEXMFDIST/web2c"
export TEXMF="{$TEXMFHOME,$TEXMFDEBIAN,$TEXMFDIST}"
export TEXMFSYSVAR="$T/user" TEXMFVAR="$T/user" TEXMFSYSCONFIG="$T/user" TEXMFCONFIG="$T/user"
export TEXMFDBS="$TEXMF" VARTEXFONTS="$T/user/fonts"
export SOURCE_DATE_EPOCH=1798049716 FORCE_SOURCE_DATE=1 TZ=UTC
mkdir -p "$T/user/tex/generic/config" "$T/user/fonts/map/pdftex" "$T/user/web2c/pdftex"
printf "english hyphen.tex\n=usenglish\n=USenglish\n=american\n" > "$T/user/tex/generic/config/language.dat"
cat "$TEXMFDEBIAN/fonts/map/dvips/lm/lm.map" "$TEXMFDIST"/fonts/map/dvips/amsfonts/{cm,cmextra,latxfont,euler,symbols}.map "$TEXMFDIST"/fonts/map/dvips/rsfs/rsfs.map > "$T/user/fonts/map/pdftex/pdftex.map"
export TEXFORMATS="$T/user/web2c/pdftex"
if ! test -e "$TEXMFDIST/ls-R"; then
    mktexlsr "$TEXMFDIST" "$TEXMFDEBIAN" > "$T/lsr.log" 2>&1
fi
if ! test -e "$T/user/web2c/pdftex/pdflatex.fmt"; then
    (cd "$T/user/web2c/pdftex"; pdftex -ini -etex -no-shell-escape -progname=pdflatex -jobname=pdflatex -interaction=nonstopmode -halt-on-error pdflatex.ini > "$T/format.log" 2>&1)
fi
pdflatex --version | head -2
kpsewhich --progname=pdflatex pdflatex.fmt
kpsewhich pdftex.map
