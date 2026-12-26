"""Recheck this collection with Python 3.10+ and, by default, pdfLaTeX."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROJECTS = (
    "above-martin",
    "euclidean-distortion",
    "hyperdegrees",
    "martin-measure",
    "powers-groups",
    "separation-modulus",
    "sharp-separation-growth",
    "sparse-tail",
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(folder, tex):
    print("\n" + folder.name, flush=True)
    for line in (folder / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split(maxsplit=1)
        if digest(folder / name) != expected:
            raise ValueError(f"File checksum differs for {folder / name}")
    subprocess.run([sys.executable, "check.py"], check=True, cwd=folder)
    if not tex:
        return
    with TemporaryDirectory() as dest:
        build = Path(dest)
        shutil.copyfile(folder / "paper.tex", build / "paper.tex")
        for _ in range(2):
            run = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", "paper.tex"],
                cwd=build, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, errors="replace")
            if run.returncode:
                print(run.stdout[-2400:])
                run.check_returncode()
        log = (build / "paper.log").read_text(errors="replace")
        if "undefined references" in log or "LaTeX Warning: Citation" in log:
            raise RuntimeError(f"Unresolved reference in {folder.name}")
        same = digest(build / "paper.pdf") == digest(folder / "paper.pdf")
        print("PDF compiled. Byte-identical." if same
              else "PDF compiled. Bytes differ. Check the TeX version.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-tex", action="store_true")
    args = parser.parse_args()
    for project in PROJECTS:
        verify(ROOT / project, not args.no_tex)
    print("\nAll file and finite checks passed. These tests do not prove the theorems.")

