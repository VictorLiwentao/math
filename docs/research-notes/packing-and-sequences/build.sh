#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796256000 FORCE_SOURCE_DATE=1 TZ=UTC
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for name in identification tammes tetrahedra subsequences; do
    for pass in 1 2 3; do
        pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode -output-directory="$out" "$name.tex" > "$out/output" || { tail -40 "$out/output"; exit 1; }
    done
    cp "$out/$name.pdf" "$name.pdf"
done
