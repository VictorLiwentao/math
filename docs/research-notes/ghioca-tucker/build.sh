#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TZ=UTC SOURCE_DATE_EPOCH=1798880400 FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode dmm.tex > build.log || { tail -35 build.log; exit 1; }
done
if grep -E 'Warning:|Overfull|Underfull|undefined references' build.log; then
  exit 1
fi
grep 'Output written' build.log
