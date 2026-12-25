#!/usr/bin/env bash
# Run in the directory containing lakefile.toml, after obtaining the mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean
lake env leanchecker -v Kalton
if [[ "${1:-}" == "--nanoda" ]]; then
    lake env leanexport Kalton -- Kalton.embedding Kalton.optimal | lake env nanoda_bin nanoda.json
fi
