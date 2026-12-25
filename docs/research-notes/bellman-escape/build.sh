#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798156800
for n in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex >build.log || { tail -35 build.log; exit 1; }
done
grep -E "Overfull|LaTeX Warning|Output written" build.log || :
python3 check.py
