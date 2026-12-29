#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if [ "$#" -eq 0 ]; then
  set -- families paths ensembles retile crossings nesting
fi
for test in "$@"; do
  case "$test" in
    families|paths|ensembles|retile|crossings|nesting) ;;
    *) printf '%s\n' "Unknown check $test" >&2; exit 2 ;;
  esac
  printf '%s\n' "Checking $test"
  python3 -B "$test.py" >"$out/$test.txt"
  diff -u "$test.txt" "$out/$test.txt"
done
