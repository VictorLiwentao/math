#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean
lake env leanchecker -v Tightness
lake env leanchecker -v Profinite
if [[ "${1:-}" == "--nanoda" ]]; then
  lake env leanexport Profinite -- Tightness.Profinite.no_tight_stage | lake env nanoda_bin nanoda.json
fi
