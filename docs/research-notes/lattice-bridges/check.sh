#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 bridges.py --width 7 --check 15 > "$out/counts"
diff -u counts.txt "$out/counts"
cat "$out/counts"
python3 cuts.py --length 8 > "$out/cuts"
diff -u cuts.txt "$out/cuts"
cat "$out/cuts"
