"""Build the complete paper index from the PDFs, subject directory and scored catalogue.

Run from a checkout with Python 3.10+ and Poppler (pdfinfo, pdftotext).
The two dates are taken from the displayed title page, never from Git or the file system.
"""
import argparse
import csv
import hashlib
import io
import json
import re
import subprocess
import unicodedata
from concurrent.futures import ThreadPoolExecutor
from datetime import date
from itertools import groupby
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NOTES = Path("docs/research-notes")
DECEMBER = NOTES / "2026-12-27-28"
WEB = "https://github.com/VictorLiwentao/math"
MONTHS = ("January February March April May June July August September October November December").split()
DATE = re.compile(r"(" + "|".join(MONTHS) + r") (\d{1,2}), (\d{4})")
# Papers without a PDF Title field, and typographical corrections to plain-text titles.
TITLES = {
    "closed-geodesics/paper.pdf": "Centralizers and higher homotopy under a finite closed geodesic hypothesis",
    "expander-cutoff/paper.pdf": "A curvature criterion for cutoff on transitive expanders",
    "expander-cutoff/window.pdf": "A two-thirds window from commuting surprise matrices",
    "fourier-entropy/addendum/potential.pdf": "A concave potential for the harmonic pivotal bound",
    "fourier-entropy/paper.pdf": "A sharp harmonic bound for Fourier entropy from pivotal indicators",
    "hierarchical-causal-models/single-parameter/paper.pdf": "Global identification along a single policy parameter in hierarchical causal models",
    "lp-separation/alternative/sequence.pdf": "Nonexistence of coarse embeddings from Lₚ[0, 1] to ℓₚ above two",
    "lp-separation/snowflakes/johnson.pdf": "A Johnson graph obstruction to coarse embeddings of nonatomic Lebesgue spaces",
    "lp-separation/snowflakes/snowflake.pdf": "Uniqueness of the snowflake exponent between Lebesgue spaces above two",
    "packing-and-sequences/identification.pdf": "Undecidability of policy-specific identification on a fixed hierarchical causal graph",
    "packing-and-sequences/subsequences.pdf": "A cycle expansion for the Chvátal–Sankoff constant",
    "packing-and-sequences/tammes.pdf": "The Tammes problem in singly exponential time",
    "packing-and-sequences/tetrahedra.pdf": "A transfer-matrix series for tetrahedron packing and a computable packing of optimal density",
    "planar-transport/area.pdf": "A planar area obstruction for transport representations of sign sums",
    "planar-transport/paper.pdf": "Cotype and support size in planar transportation cost spaces",
    "uniform-rigidity/lower.pdf": "Parallel chords and conditional variance below two",
}
PROJECTS = {
    "interlaced-mixing": ("Theorem A, finite patterns and consecutive sums", "interlaced-mixing"),
    "lp-separation": ("Theorem A and sequence targets in Theorem B", "lp-coarse-embeddings"),
    "ballier-stein-domino": ("Counterexample", "ballier-stein-domino"),
    "borel-unified": ("Euclidean theorem", "borel-equidecomposition"),
    "first-passage-shapes": ("Shape criterion", "fpp-limit-shapes"),
    "kalton-stability": ("Embedding and sharpness", "kalton-stable-embeddings"),
    "lieb-oxford": ("Series and error bound", "lieb-oxford"),
    "nirenberg-problem": ("Spectral criterion", "nirenberg-problem"),
    "witsenhausen-counterexample": ("Value and selection", "witsenhausen-counterexample"),
}
BOOK = Path("results/graph-theory/book-ramsey-103-183/book-ramsey-constructions.pdf")


# These three sources give dates in plain text rather than a linked title-page date.
FIRST_PROJECTS = {
    "borel-unified/paper.pdf": "294f62b29bbe90411110abc0d8861b0bc9d0a9bb/docs/research-notes/borel-equidecomposition/paper.pdf",
    "kalton-stability/paper.pdf": "294f62b29bbe90411110abc0d8861b0bc9d0a9bb/docs/research-notes/kalton-stability/paper.pdf",
    "kazhdan-lusztig-polynomials/masks.pdf": "69ceffc12290e11de3bf6cba4451a006e36a2328/docs/research-notes/kazhdan-lusztig-polynomials/masks.pdf",
}
PRE_ARCHIVE = "c6773c12f64c4e964566fd458f604cbb0d9e7ad8"
PINNED_PDF = re.compile(r"https://github.com/VictorLiwentao/[\w-]+/blob/[0-9a-f]{40}/[^\s}]+?[.]pdf")


def earlier_version(pdf, drafts):
    if pdf in drafts:
        return f"{WEB}/blob/{PRE_ARCHIVE}/{drafts[pdf]}"
    if pdf.is_relative_to(NOTES):
        prior = FIRST_PROJECTS.get(str(pdf.relative_to(NOTES)))
        if prior:
            return f"{WEB}/blob/{prior}"
    # Only accept the manuscript's own filename. Some papers also cite other PDFs.
    for url in PINNED_PDF.findall((ROOT / pdf.with_suffix(".tex")).read_text()):
        if url.endswith("/" + pdf.name):
            return url
    return ""


def page_data(path):
    pdf = ROOT / path
    if not pdf.with_suffix(".tex").is_file():
        raise ValueError(f"Missing TeX source for {path}")
    page = subprocess.check_output(["pdftotext", "-f", "1", "-l", "1", "-layout", pdf, "-"]).decode()
    dates = [line for line in page.splitlines() if len(DATE.findall(line)) == 2]
    if len(dates) != 1:
        raise ValueError(f"Check the two displayed dates on {path}")
    line = dates[0].lower()
    first, last = (date(int(y), MONTHS.index(m) + 1, int(d)) for m, d, y in DATE.findall(dates[0]))
    if last < first or not ("revised" in line or "archive edition" in line):
        raise ValueError(f"Unexpected date label in {path}")
    meta = subprocess.check_output(["pdfinfo", pdf]).decode()
    title = re.search(r"^Title: +(.+)", meta, re.M)
    pages = int(re.search(r"^Pages:\s+(\d+)", meta, re.M)[1])
    return dict(title=title[1].strip() if title else "", pages=pages,
                first_date=first.isoformat(), first_kind="PDF archived" if "archived" in line else "Draft",
                latest_date=last.isoformat(), latest_kind="Revision" if "revised" in line else "Archive edition",
                sha256=hashlib.sha256(pdf.read_bytes()).hexdigest())


def subject_index():
    fields = {}
    guide = (ROOT / NOTES / "README.md").read_text()
    for section in guide.split("\n### ")[1:]:
        for folder in re.findall(r"\]\(([\w-]+)/\)", section):
            fields[folder] = section.splitlines()[0]
    for folder in (ROOT / NOTES).iterdir():
        if folder.is_dir() and f"]({folder.name}/)" not in guide:
            raise ValueError(f"Add {folder.name} to the research directory")
    return fields


def december_index():
    hub = ROOT / DECEMBER
    papers, drafts = {}, {}
    for item in json.loads((hub / "index.json").read_text())["documents"]:
        draft = item["manuscript"]
        files = [(draft, item["sha256"])]
        if draft.endswith(".pdf"):
            papers[DECEMBER / draft] = (item["title"], item["topic"], "December draft")
        if "preprint" in item:
            pre = item["preprint"]
            drafts[DECEMBER / pre["pdf"]] = DECEMBER / draft
            files.extend([(pre["pdf"], pre["sha256"]), (pre["source"], pre["source_sha256"])])
            papers[DECEMBER / pre["pdf"]] = (pre["title"], item["topic"], "December preprint")
        for file, expected in files:
            if hashlib.sha256((hub / file).read_bytes()).hexdigest() != expected:
                raise ValueError(f"Stale checksum in the December index for {file}")
    return papers, drafts


def build():
    catalogue = {Path(row["draft_url"].split("/main/")[1]): row
                 for row in json.loads((ROOT / "catalogue.json").read_text())["drafts"]}
    fields = subject_index()
    december, drafts = december_index()
    pdfs = sorted(p.relative_to(ROOT) for d in [NOTES, "docs/expositions", "results"]
                  for p in (ROOT / d).rglob("*.pdf"))
    with ThreadPoolExecutor(max_workers=4) as pool:
        rows = list(pool.map(page_data, pdfs))
    for pdf, row in zip(pdfs, rows):
        coverage, lean = "", ""
        if pdf.parent in catalogue:
            record = catalogue[pdf.parent]
            row["title"], field, collection = record["title"], record["field"], "Scored catalogue"
            coverage, lean = record["lean"]["coverage"], record["lean"]["source"] or ""
        elif pdf == BOOK:
            row["title"], field, collection = "Two exact book Ramsey numbers", "Graph theory", "Construction"
        elif pdf in december:
            row["title"], field, collection = december[pdf]
        elif pdf.is_relative_to(NOTES):
            rel = pdf.relative_to(NOTES)
            field, collection = fields[rel.parts[0]], "Working paper"
            row["title"] = TITLES.get(str(rel), row["title"])
            if str(rel.parent) in PROJECTS:
                coverage, project = PROJECTS[str(rel.parent)]
                lean = "https://github.com/VictorLiwentao/" + project
            elif str(rel.parent) == "ghioca-tucker":
                coverage, lean = "Density, periodic support and variation", f"{WEB}/tree/main/{pdf.parent}/lean"
            elif str(rel.parent) == "regular-languages/tightness":
                coverage, lean = "Section 4", f"{WEB}/tree/main/{pdf.parent}/lean"
        else:
            field = "Learning theory" if "regularization" in pdf.name else "Set theory"
            collection = "Exposition"
        if not row["title"]:
            raise ValueError(f"No title for {pdf}")
        row.update(field=field, collection=collection, pdf=f"{WEB}/blob/main/{pdf}",
                   tex=f"{WEB}/blob/main/{pdf.with_suffix('.tex')}", notes=f"{WEB}/tree/main/{pdf.parent}",
                   earlier_version=earlier_version(pdf, drafts), lean_scope=coverage, lean=lean)
    return sorted(rows, key=sort_key)


def sort_key(row):
    text = re.sub(r"^(a|an|the) ", "", row["title"].casefold())
    return "".join(c for c in unicodedata.normalize("NFKD", text) if c.isalnum() or c == " ")


def export(rows):
    buf = io.StringIO()
    cols = "title field collection pages first_date first_kind latest_date latest_kind pdf tex notes earlier_version lean_scope lean sha256"
    writer = csv.DictWriter(buf, fieldnames=cols.split(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    groups = [(k, list(g)) for k, g in groupby(rows, lambda r: sort_key(r)[0].upper())]
    lines = ["# Papers A–Z", "",
             "[Home](../) · [Subject directory](research-notes/) · [Full data and SHA-256 hashes](library.csv) · [Checks](verification.md)", "",
             f"**{len(rows)} PDFs.** Select a title for the paper, or open its sources and notes. "
             "The list includes earlier versions, partial results and expositions. "
             "Several files may concern one problem. Initial articles are ignored for sorting.", "",
             "Earlier links open a pinned working draft, predecessor paper or archive copy where available. "
             "A draft can have different authorship, hypotheses or conclusions. Read the current project notes for changes.", "",
             "The first date records a draft or a documented PDF archive date (†). "
             "The second records a revision or an archive edition (‡) prepared for presentation. "
             "See the [date labels](library.csv) for the distinction. Dates use year-month-day.", "",
             " · ".join(f"[{k}](#{k.lower()})" for k, _ in groups), ""]
    for letter, entries in groups:
        lines.extend([f"## {letter}", "", "| Paper | First | Latest | Materials |", "| :--- | --- | --- | :--- |"])
        for row in entries:
            pdf = Path(row["pdf"].split("/main/")[1])
            title = row["title"].replace("|", r"\|")
            folder = Path("..") / pdf.parent
            first = row["first_date"] + (" †" if row["first_kind"] == "PDF archived" else "")
            last = row["latest_date"] + (" ‡" if row["latest_kind"] == "Archive edition" else "")
            earlier = f" · [Earlier]({row['earlier_version']})" if row["earlier_version"] else ""
            lines.append(f"| [{title}](../{pdf}) | {first} | {last} | "
                         f"[TeX](../{pdf.with_suffix('.tex')}) · [Notes]({folder}/){earlier} |")
        lines.extend(["", "[Back to top](#papers-az)", ""])
    return {"docs/library.csv": buf.getvalue(), "docs/papers.md": "\n".join(lines)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on stale indexes without writing files")
    args = parser.parse_args()
    papers = build()
    for name, value in export(papers).items():
        dest = ROOT / name
        if args.check:
            if not dest.exists() or dest.read_text() != value:
                raise SystemExit(f"{name} is stale. Run python3 scripts/build_library.py.")
        else:
            dest.write_text(value)
    print(f"Indexed {len(papers)} papers with matching TeX sources and two displayed dates.")
