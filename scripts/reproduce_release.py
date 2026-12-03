"""Rebuild the December research release in isolation and compare the committed PDFs."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAPERS = {
    "compact-tractable-one-point-gap": "compact-tractable-one-point-gap",
    "finite-moment-tukey-nonuniqueness": "finite-moment-tukey-nonuniqueness",
    "madiman-magnitude-brunn-minkowski": "madiman-all-exponents",
    "radial-mixtures-kneser-poulsen": "radial-mixtures-kneser-poulsen",
    "sharp-radius-noncentral-sections": "sharp-radius-all-sections",
}


def rebuild(folder, write, editorial=True):
    source = folder / (folder.name + ".tex")
    committed = source.with_suffix(".pdf")
    env = {**os.environ, "SOURCE_DATE_EPOCH": "1796256000", "FORCE_SOURCE_DATE": "1", "TZ": "UTC"}
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        # Keep the working directory, input name, and engine flags stable for both passes.
        for tex in folder.glob("*.tex"):
            shutil.copy(tex, out)
        command = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", source.name]
        for _ in range(2):
            proc = subprocess.run(command, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.returncode:
                raise SystemExit(proc.stdout.decode(errors="replace")[-5000:])
        log = source.with_suffix(".log").name
        warnings = [line for line in (out / log).read_text(errors="replace").splitlines()
                    if "undefined" in line.lower() or "Overfull " in line or "Rerun to get" in line]
        if editorial and warnings:
            raise SystemExit(f"{source.name}\n" + "\n".join(warnings))
        product = (out / committed.name).read_bytes()
        if write:
            committed.write_bytes(product)
        elif committed.read_bytes() != product:
            raise SystemExit(f"{committed.name} differs. Check the TeX distribution recorded in docs/research-release.md.")
        print(hashlib.sha256(product).hexdigest(), committed.relative_to(ROOT), flush=True)


def audit_reader_statements():
    names = ["smallScaleMagnitude", "finiteMomentDepth", "closedBallDensity", "rectangleReversal",
             "planarRadialContraction"]
    targets = ["DecemberRelease." + name + "_proved" for name in names]
    cmds = ["import SolvedProblems.DecemberRelease", *("#print axioms " + name for name in targets)]
    out = subprocess.check_output(["lake", "env", "lean", "--stdin"], cwd=LEAN, text=True, input="\n".join(cmds) + "\n")
    dependencies = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out))
    for name in targets:
        if name not in dependencies or set(dependencies[name].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axiom report for {name}\n{out}")
    print(out, end="")


def fetch_mathlib_cache(configs):
    pending = ["SolvedProblems.DecemberRelease"]
    for config in configs:
        spec = json.loads((LEAN / config).read_text())
        pending.extend([spec["solution_module"], spec["challenge_module"]])
    visited, mathlib = set(), set()
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        source = LEAN / (module.replace(".", "/") + ".lean")
        imports = re.findall(r"^(?:(?:public|meta) )*import ([\w.]+)", source.read_text(), re.MULTILINE)
        for name in imports:
            if name.startswith("Mathlib"):
                mathlib.add(name)
            elif name.startswith(("SolvedProblems.", "Statements.")):
                pending.append(name)
    subprocess.run(["lake", "exe", "cache", "get", *sorted(mathlib)], cwd=LEAN, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="*", metavar="SLUG", help="default: all five papers")
    parser.add_argument("--write-pdfs", action="store_true", help="replace PDFs after editing TeX")
    proofs = parser.add_mutually_exclusive_group()
    proofs.add_argument("--lean", action="store_true", help="also build the reader statements and replay all selected targets")
    parser.add_argument("--all-pdfs", action="store_true", help="also reproduce the 78 PDFs revised for proof status")
    proofs.add_argument("--lean-only", action="store_true", help="run only the Lean builds, axiom audit and comparators")
    parser.add_argument("--fetch-cache", action="store_true", help="fetch the pinned mathlib artifacts needed for the Lean check")
    args = parser.parse_args()
    if args.fetch_cache and not (args.lean or args.lean_only):
        parser.error("--fetch-cache requires --lean or --lean-only")
    if args.lean_only and (args.all_pdfs or args.write_pdfs):
        parser.error("--lean-only cannot be combined with PDF options")
    selected = args.papers or list(PAPERS)
    for slug in selected:
        if slug not in PAPERS:
            parser.error(f"Unknown paper {slug}. Choose from {', '.join(PAPERS)}.")
    if not args.lean_only:
        for slug in selected:
            folder, = (ROOT / "results").glob("*/" + slug)
            rebuild(folder, args.write_pdfs)
            if (folder / "verify.py").exists():
                subprocess.run([sys.executable, "verify.py"], cwd=folder, check=True)
        if args.all_pdfs:
            record = json.loads((LEAN / "verification/2026-12-03-research-release.json").read_text())
            for name in record["status_corrected_pdfs"]:
                rebuild((ROOT / name).parent, args.write_pdfs, editorial=False)
    if args.lean or args.lean_only:
        configs = [Path("submissions", PAPERS[slug], "comparator.json") for slug in selected]
        if args.fetch_cache:
            fetch_mathlib_cache(configs)
        subprocess.run(["lake", "build", "SolvedProblems.DecemberRelease"], cwd=LEAN, check=True)
        audit_reader_statements()
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
        for config in configs:
            spec = json.loads((LEAN / config).read_text())
            subprocess.run(["lake", "build", spec["challenge_module"], spec["solution_module"]], cwd=LEAN, check=True)
            subprocess.run([sys.executable, "check_proofs.py", "--config", config, "--con-ron", Path(prefix, "bin", "con-ron")],
                           cwd=LEAN, check=True)


if __name__ == "__main__":
    main()
