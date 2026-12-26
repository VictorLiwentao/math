#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798243200
for i in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex >build.log || { tail -30 build.log; exit 1; }
done
grep -E 'Overfull|LaTeX Warning|Output written' build.log || :
