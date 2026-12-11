"""Replay the standalone example in the repository's manuscript checks."""
from pathlib import Path
import subprocess
import sys

checks = Path(__file__).resolve().parent / "checks"
result = subprocess.check_output([sys.executable, "certificate.py"], cwd=checks, text=True)
if result != (checks / "certificate.txt").read_text(encoding="utf-8"):
    raise SystemExit("Certificate output differs from checks/certificate.txt")
print(result, end="")
