#!/bin/sh
set -eu
cd "$(dirname "$0")"
for round in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error -file-line-error paper.tex > compile.log || { tail -40 compile.log; exit 1; }
done
if grep -E 'Overfull|undefined references|LaTeX Warning|multiply defined' paper.log; then
    exit 1
fi
grep 'Output written' paper.log
python3 check.py > actual.txt
diff -u verification.txt actual.txt
cat actual.txt
