#!/bin/sh
set -eu
for i in 1 2 3
do
 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex > build.log
done
if grep -E 'LaTeX Warning|Overfull|undefined references' paper.log
then
 exit 1
fi
grep 'Output written' paper.log
python3 check.py | diff -u check.log -
