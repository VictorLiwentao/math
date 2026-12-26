#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798156800
out=$(mktemp -d .build.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
for f in paper lower near; do
  for pass in 1 2; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$out" "$f.tex" > "$out/run.log" || { tail -35 "$out/run.log"; exit 1; }
  done
  grep -E 'Overfull|LaTeX Warning|Output written' "$out/run.log" || :
  cp "$out/$f.pdf" "$f.pdf"
done
