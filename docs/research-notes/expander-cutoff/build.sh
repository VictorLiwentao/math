#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798156800
out=$(mktemp -d .build.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
pandoc paper.md -o "$out/paper.pdf" -V geometry:margin=1in -V fontsize=11pt -V colorlinks=true
cp "$out/paper.pdf" paper.pdf
pandoc window.md -o "$out/window.pdf" -V geometry:margin=1in -V fontsize=11pt -V colorlinks=true
cp "$out/window.pdf" window.pdf
