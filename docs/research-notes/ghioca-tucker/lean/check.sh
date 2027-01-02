#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build DMM
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean Audit.lean > "$report"
python3 check_audit.py "$report"
lake env leanchecker DMM
