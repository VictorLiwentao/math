"""Reproduce research manuscripts and replay the Lean checks for individual editions."""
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


SECOND_PACKAGES = {
    "information-fluctuation-limits": [
        "information-extremal-variance",
        "information-limit-classification",
        "information-limit-realization",
        "information-fluctuation-limits",
    ],
    "probability-simplex-magnitude": [
        "probability-simplex-interpolation",
        "probability-simplex-magnitude",
    ],
    "discrete-entropy-of-differences": [
        "discrete-entropy-of-differences-sharpness",
        "discrete-entropy-of-differences-all-orders",
        "discrete-entropy-of-differences",
    ],
    "uncountable-classes-no-borel-hypergraph": [
        "uncountable-hypergraph-diagonal",
        "uncountable-classes-no-borel-hypergraph",
    ],
    "magnitude-first-variation": [
        "magnitude-first-variation-classification",
    ],
    "diameter-disk-selection": [
        "diameter-disk-selection",
        "diameter-disk-fifth-origin",
        "diameter-disk-fifth-maximum",
    ],
    "shortest-interval-positive-scores": [
        "shortest-interval-positive-scores",
    ],
    "banach-compact-infinite-magnitude": [
        "banach-dimensional-classification",
        "banach-compact-infinite-magnitude",
    ],
    "profinite-projective-satisfaction": [
        "profinite-graph-interpretation",
        "profinite-projective-completeness",
        "profinite-vietoris-completeness",
        "profinite-computable-truth-degree",
    ],
    "square-roots-lebesgue-automorphisms": [
        "power-loci-finite-reduction",
    ],
}

THIRD_PACKAGES = {
    "heavy-tail-renyi-obstruction": [
        "heavy-tail-renyi-obstruction",
        "renyi-sharp-power-cutoff",
    ],
    "triangle-tukey-characterization": [
        "triangle-tukey-characterization",
    ],
    "unit-balls-pinched-curvature": [
        "unit-balls-pinched-curvature",
        "unit-balls-pinched-curvature-hyperbolic",
    ],
    "unique-tukey-median-off-sample": [
        "unique-tukey-median-off-sample-even",
    ],
    "wet-part-good-sample-sizes": [
        "wet-part-two-circles",
        "wet-part-natural-density",
        "wet-part-logarithmic-density",
    ],
    "shortest-interval-complexity": [
        "shortest-interval-complexity",
    ],
    "box-magnitude-inclusion-exclusion": [
        "box-magnitude-inclusion-exclusion",
        "box-five-dimensional-trial",
        "box-four-dimensional-common-face",
        "box-inclusion-exclusion-counterexample",
    ],
    "compact-euclidean-microscopic-weighting": [
        "microscopic-weighting-coercive-stability",
    ],
    "projective-amorphous-powers": [
        "projective-amorphous-powers",
        "projective-amorphous-powers-equivalence",
        "projective-amorphous-powers-extraction",
        "projective-amorphous-powers-indiscernibles",
        "projective-amorphous-powers-pregeometry",
        "projective-amorphous-powers-sufficiency",
        "projective-amorphous-powers-support",
        "projective-amorphous-powers-zf-coordinate",
        "projective-amorphous-powers-zf-ordered-images",
    ],
    "growing-schatten-soft-edge": [
        "growing-schatten-soft-edge-monotonicity",
    ],
}

FOURTH_PACKAGES = {
    "finite-sample-magnitude-discontinuity": ["finite-sample-magnitude-discontinuity"],
    "finite-magnitude-collapse": ["finite-magnitude-collapse"],
    "meromorphic-euclidean-magnitude": ["meromorphic-euclidean-magnitude"],
    "gue-schatten-deviation": ["gue-schatten-typical-scale"],
    "hausdorff-gauge-profile-cardinality": ["hausdorff-gauge-profile-cardinality"],
    "sharp-ball-body-range": ["sharp-ball-body-range"],
    "iid-forecast-extension": ["iid-forecast-extension"],
    "resistance-adjacency": ["resistance-adjacency-quadratic-lower", "resistance-adjacency-quadratic-upper"],
    "rado-prime-ideal": ["rado-prime-ideal", "rado-prime-ideal-atoms"],
    "fixed-radius-hyperbolic-shattering": ["fixed-radius-hyperbolic-shattering"],
}

FIFTH_PACKAGES = {
    "log-concave-process-information": [
        "log-concave-process-information",
    ],
    "fixed-dimension-magnitude-continuity": [
        "fixed-dimension-magnitude-moving-segments",
    ],
    "lens-median-breakdown": [
        "lens-median-breakdown",
    ],
    "nonseparable-forecast-scores": [
        "nonseparable-forecast-scores",
    ],
    "affine-compactness": [
        "affine-compactness-positive-full",
        "affine-compactness-obstruction",
    ],
    "hyperbolic-quotient-ball-capacity": [
        "hyperbolic-quotient-ball-capacity",
    ],
    "halfspace-vc-smooth-surfaces": [
        "halfspace-vc-smooth-surfaces-hyperbolic",
        "halfspace-vc-smooth-surfaces",
    ],
    "finite-choice-frucht": [
        "finite-choice-frucht-principles",
        "finite-choice-frucht",
    ],
    "frucht-and-weak-antifoundation": [
        "frucht-and-weak-antifoundation-implication",
        "frucht-and-weak-antifoundation",
    ],
    "lax-eigenfunction-integrality": [
        "jack-lax-normalization-uniqueness",
        "jack-lax-integrality-ingredients",
        "jack-lax-integral-rows-and-columns",
        "jack-lax-zero-tail-specialization",
        "jack-lax-integrality-through-five",
    ],
}

EDITIONS = {
    "fifth": ("FifthResearchRelease", FIFTH_PACKAGES),
    "fourth": ("FourthResearchRelease", FOURTH_PACKAGES),
    "first": ("DecemberRelease", {s: [p] for s, p in PAPERS.items()}),
    "second": ("SecondResearchRelease", SECOND_PACKAGES),
    "third": ("ThirdResearchRelease", THIRD_PACKAGES),
}

READER_TARGETS = {
    "FifthResearchRelease": [
        "informationProcess", "movingSegments", "lensBreakdown", "forecastScores", "affineAverage",
        "graphBalls", "planeComparisons", "finiteChoice", "weakFrucht", "jackUniqueness",
    ],
    "FourthResearchRelease": [
        "finiteStars", "sparseCollapse", "finiteContinuation", "spectralScale", "profileCardinality",
        "ballBodyRange", "forecastExtension", "resistanceQueries", "radoSelection", "thickSurfaceBound",
    ],
    "ThirdResearchRelease": [
        "renyiCutoff", "triangleIdentification", "torusShattering", "offSampleMedian",
        "wetLogarithmic", "unidentifiableLength", "boxDefect", "microscopicStability",
        "supportedPowers", "edgeMonotonicity",
    ],
    "DecemberRelease": [
        "smallScaleMagnitude", "finiteMomentDepth", "closedBallDensity", "rectangleReversal",
        "planarRadialContraction",
    ],
    "SecondResearchRelease": [
        "informationGap", "simplexCounterexample", "differenceMajorization", "noBorelHypergraph",
        "ellipsoidEquality", "diameterDiskMaximum", "noGaussianMixtureScore", "finiteDimensionCriterion",
        "Towers.profiniteHardness", "rootReduction",
    ],
}


INLINE_REFERENCES = {
    "docs/research-notes/lattice-bridges/similarity.pdf",
    "results/graph-theory/book-ramsey-103-183/book-ramsey-constructions.pdf",
    "docs/research-notes/expander-cutoff/paper.pdf",
    "docs/research-notes/expander-cutoff/window.pdf",
    "docs/research-notes/fourier-entropy/paper.pdf",
    "docs/research-notes/fourier-entropy/addendum/potential.pdf",
    "docs/research-notes/planar-transport/area.pdf",
    "docs/research-notes/frankl-weighted-equivalence/frankl-weighted-equivalence.pdf",
    "docs/research-notes/vaught-elementary-envelope/vaught-elementary-envelope.pdf",
}


def rebuild(folder, write, editorial=True, check_citations=False, source=None):
    if source is None:
        source = folder / (folder.name + ".tex")
    committed = source.with_suffix(".pdf")
    env = {**os.environ, "SOURCE_DATE_EPOCH": "1796256000", "FORCE_SOURCE_DATE": "1", "TZ": "UTC"}
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        # Keep the working directory, input name, and engine flags stable for both passes.
        for pattern in ("*.tex", "*.png"):
            for asset in folder.glob(pattern):
                shutil.copy(asset, out)
        command = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", source.name]
        for iteration in range(4):
            proc = subprocess.run(command, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.returncode:
                raise SystemExit(proc.stdout.decode(errors="replace")[-5000:])
            log = source.with_suffix(".log").name
            result = (out / log).read_text(errors="replace")
            if iteration >= 1 and "Rerun to get" not in result and "Label(s) may have changed" not in result:
                break
        warnings = [line for line in (out / log).read_text(errors="replace").splitlines()
                    if "undefined" in line.lower() or "Overfull " in line or "Rerun to get" in line]
        if editorial and warnings:
            raise SystemExit(f"{source.name}\n" + "\n".join(warnings))
        if check_citations:
            aux = (out / source.with_suffix(".aux").name).read_text()
            cited = {key for group in re.findall(r"\\citation\{([^}]+)\}", aux)
                     for key in group.split(",")}
            entries = set(re.findall(r"\\bibcite\{([^}]+)\}", aux))
            # Some supplementary notes cite primary sources directly via
            # hyperlinks. Never allow a missing bibliography in catalogue papers.
            relative = str(committed.relative_to(ROOT))
            if relative in INLINE_REFERENCES and not entries and not cited:
                text = source.read_text()
                if not re.search(r"\\(?:href|url)\{https?://", text):
                    raise SystemExit(f"{relative} has no linked references")
            elif not entries or cited != entries:
                raise SystemExit(f"{source.name}: uncited entries {sorted(entries - cited)}, "
                                 f"missing entries {sorted(cited - entries)}")
        product = (out / committed.name).read_bytes()
        if write:
            committed.write_bytes(product)
        elif committed.read_bytes() != product:
            raise SystemExit(f"{committed.name} differs. Check the TeX distribution recorded in docs/research-release.md.")
        print(hashlib.sha256(product).hexdigest(), committed.relative_to(ROOT), flush=True)


def audit_reader_statements(module, transcript_dir):
    targets = [f"{module}.{name}_proved" for name in READER_TARGETS[module]]
    cmds = [f"import SolvedProblems.{module}", *("#print axioms " + name for name in targets)]
    out = subprocess.check_output(["lake", "env", "lean", "--stdin"], cwd=LEAN, text=True, input="\n".join(cmds) + "\n")
    dependencies = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out))
    for name in targets:
        if name not in dependencies or set(dependencies[name].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axiom report for {name}\n{out}")
    if transcript_dir:
        (transcript_dir / "reader-axioms.txt").write_text(out)
    print(out, end="")


def fetch_mathlib_cache(configs, reader):
    pending = [f"SolvedProblems.{reader}"] if reader else []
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


def companion_checks(folder):
    """Keep the selected-paper and full-library checks in sync."""
    verifier = folder / "verify.py"
    if verifier.is_file():
        yield verifier
    yield from sorted(folder.glob("check_*.py"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="*", metavar="SLUG", help="default: all papers in the selected edition")
    parser.add_argument("--edition", choices=EDITIONS, default="first")
    parser.add_argument("--write-pdfs", action="store_true", help="replace PDFs after editing TeX")
    proofs = parser.add_mutually_exclusive_group()
    proofs.add_argument("--lean", action="store_true", help="also build the reader statements and replay all selected targets")
    parser.add_argument("--score-above", type=int, metavar="N",
                        help="rebuild every paper whose highest catalogue score exceeds N and check its citations")
    parser.add_argument("--all-manuscripts", action="store_true",
                        help="reproduce every catalogue paper, exposition and PDF research note, with citations and checks")
    parser.add_argument("--all-pdfs", action="store_true", help="also reproduce the 78 PDFs revised for proof status")
    proofs.add_argument("--lean-only", action="store_true", help="run only the Lean builds, axiom audit and comparators")
    parser.add_argument("--fetch-cache", action="store_true", help="fetch the pinned mathlib artifacts needed for the Lean check")
    proofs.add_argument("--comparators-only", action="store_true", help="replay selected comparator packages without the reader audit")
    proofs.add_argument("--reader-only", action="store_true", help="build and audit the selected edition's reader statements")
    parser.add_argument("--transcripts", type=Path, metavar="DIRECTORY", help="save the raw output of each proof check")
    args = parser.parse_args()
    proof_only = args.lean_only or args.comparators_only or args.reader_only
    reader, packages = EDITIONS[args.edition]
    if args.transcripts:
        if not (args.lean or proof_only):
            parser.error("--transcripts requires a Lean check")
        args.transcripts.mkdir(parents=True, exist_ok=True)
    if args.fetch_cache and not (args.lean or proof_only):
        parser.error("--fetch-cache requires a Lean check")
    if proof_only and (args.all_pdfs or args.write_pdfs):
        parser.error("proof-only checks cannot be combined with PDF options")
    if args.all_manuscripts:
        if args.papers or args.edition != "first" or args.lean or proof_only or args.all_pdfs or args.score_above is not None:
            parser.error("--all-manuscripts selects its own papers and companion checks")
        roots = (ROOT / "results", ROOT / "docs" / "expositions", ROOT / "docs" / "research-notes")
        papers = sorted(pdf for root in roots for pdf in root.rglob("*.pdf"))
        checks = set()
        for pdf in papers:
            source = pdf.with_suffix(".tex")
            if not source.exists():
                parser.error(f"missing manuscript source {source.relative_to(ROOT)}")
            rebuild(pdf.parent, args.write_pdfs, check_citations=True, source=source)
            checks.update(companion_checks(pdf.parent))
        for check in sorted(checks):
            subprocess.run([sys.executable, check.name], cwd=check.parent, check=True)
        print(f"{len(papers)} manuscripts and {len(checks)} companion checks.")
        return
    if args.score_above is not None:
        if args.papers or args.edition != "first" or args.lean or proof_only or args.all_pdfs:
            parser.error("--score-above selects its own manuscripts and runs PDF checks")
        if not 0 <= args.score_above <= 100:
            parser.error("--score-above expects a score between 0 and 100")
        catalogue = json.loads((ROOT / "catalogue.json").read_text())
        selected = [row for row in catalogue["drafts"]
                    if max(row["significance"]["scores"]) > args.score_above]
        finite_checks = 0
        for row in sorted(selected, key=lambda r: (-max(r["significance"]["scores"]), r["title"].casefold())):
            slug = row["draft_url"].rsplit("/", 1)[-1]
            folder, = (ROOT / "results").glob("*/" + slug)
            rebuild(folder, args.write_pdfs, check_citations=True)
            for check in companion_checks(folder):
                subprocess.run([sys.executable, check.name], cwd=folder, check=True)
                finite_checks += 1
        print(f"{len(selected)} manuscripts with a score above {args.score_above}, {finite_checks} companion checks.")
        return
    selected = args.papers or list(packages)
    for slug in selected:
        if slug not in packages:
            parser.error(f"Unknown paper {slug}. Choose from {', '.join(packages)}.")
    if not proof_only:
        for slug in selected:
            folder, = (ROOT / "results").glob("*/" + slug)
            rebuild(folder, args.write_pdfs)
            for check in companion_checks(folder):
                subprocess.run([sys.executable, check.name], cwd=folder, check=True)
        if args.all_pdfs:
            record = json.loads((LEAN / "verification/2026-12-03-research-release.json").read_text())
            for name in record["status_corrected_pdfs"]:
                rebuild((ROOT / name).parent, args.write_pdfs, editorial=False)
    if args.lean or proof_only:
        configs = [] if args.reader_only else [Path("submissions", key, "comparator.json")
                                                for slug in selected for key in packages[slug]]
        if args.fetch_cache:
            fetch_mathlib_cache(configs, None if args.comparators_only else reader)
        if not args.comparators_only:
            subprocess.run(["lake", "build", f"SolvedProblems.{reader}"], cwd=LEAN, check=True)
            audit_reader_statements(reader, args.transcripts)
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
        for config in configs:
            spec = json.loads((LEAN / config).read_text())
            subprocess.run(["lake", "build", spec["challenge_module"], spec["solution_module"]], cwd=LEAN, check=True)
            command = [sys.executable, "check_proofs.py", "--config", config,
                       "--con-ron", Path(prefix, "bin", "con-ron")]
            print(f"Comparing {config.parent.name}", flush=True)
            if args.transcripts:
                log = args.transcripts / (config.parent.name + ".txt")
                with log.open("wb") as handle:
                    result = subprocess.run(command, cwd=LEAN, stdout=handle, stderr=subprocess.STDOUT)
                print(log.read_text(), end="", flush=True)
                result.check_returncode()
            else:
                subprocess.run(command, cwd=LEAN, check=True)


if __name__ == "__main__":
    main()
