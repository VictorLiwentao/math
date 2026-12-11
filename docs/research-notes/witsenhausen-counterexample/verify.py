"""Replay the inverse-threshold examples for the manuscript build."""
from pathlib import Path
import subprocess
import sys

checks = Path(__file__).resolve().parent / "checks"
subprocess.run([sys.executable, "check.py"], cwd=checks, check=True)
