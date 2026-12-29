# Reproducing the checks

[All drafts](../results/README.md) · [Lean formalizations](../lean/README.md)

Run these commands from the repository root. The scripts have been tested with Python 3.12. The checks use the Python standard library, SymPy, mpmath, NumPy and SciPy. The ReLU cone-sign check uses mpmath and the Gaussian attention covariance check uses NumPy and SciPy.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install sympy==1.14.0 mpmath==1.3.0 numpy==2.3.5 scipy==1.17.0
python scripts/verify.py
```

The runner discovers each note’s `verify.py`, prints its output, and exits with a failure status if any check fails. To reproduce just the parking-function counterexample, run the following in any checkout with Python 3.12.

```sh
python3 results/algebraic-combinatorics/parking-excedances/verify.py
```

The last line gives the scaled Laguerre expression.

```text
B^2 - AC = -1177338341095610033551509654796761547971187113984
```

The negative sign certifies a failure of the Laguerre inequality. The proof explains why that single witness settles the universal conjecture. For general theorems such as type-D interlacing, the scripts compare finite examples with the statement and the PDF supplies the proof for all parameters. Each note describes what its own check covers.

For the five December papers, the release record identifies each kernel, checked theorem and comparison with the original question. It also gives the command that reproduces all 83 revised PDFs. [December research release](research-release.md)

## Rebuilding a PDF

The PDF and its matching LaTeX source sit together. With a TeX installation providing pdfLaTeX, latexmk, Latin Modern, and the packages listed in the source, run the build from the note’s directory. The surface map-graph note builds with the following commands.

```sh
cd results/graph-theory/surface-map-cliques
latexmk -pdf -interaction=nonstopmode -halt-on-error surface-map-cliques.tex
```

## Adding a note

Place the PDF, LaTeX source, and a short README under `results/<topic>/<problem>/`. Use the same byline on the result page, PDF title page, PDF metadata and citation. Preserve the original drafting credit when issuing a new edition. Link the original question and state the hypotheses beside the claim. A computational check named `verify.py` is picked up by the runner. Add its summary, PDF link and score to the table in its field’s README. Record the original proposer, year, source and significance rationale in the [scores index](scores-and-sources.md). When a Lean theorem accompanies the note, add its declaration and scope to the [formalization index](../lean/README.md). In the Lean proof column, link “Main theorem” or “Partial” to the proof module. This supplies the status and link for both the homepage archive and the alphabetical index.

After updating the draft’s `citations.bib` entry and both catalogue tables, run `python3 scripts/build_catalogue.py` from the repository root. This refreshes the [results on the main README](../README.md#problems-and-results-by-field), the [alphabetical index](../results/README.md), the [searchable table](../results/search.csv), `catalogue.json` and the individual `citation.bib` downloads. Use `python3 scripts/build_catalogue.py --check` to verify that the exports match their sources.

## Checking the library

From the repository root, install Poppler (the commands are named `pdfinfo` and `pdftotext`) and use Python 3.10 or later.

```sh
python3 scripts/build_catalogue.py --check
python3 scripts/build_library.py --check
```

The first command checks the scored catalogue. The second reads the first page of every paper under `results/`, `docs/research-notes/` and `docs/expositions/`. It checks both displayed dates, the matching TeX source, the December collection hashes and the subject directory, then compares the generated [A–Z list](papers.md) and [CSV](library.csv) with the files on disk. The separate December index PDF is a finding aid. A manuscript can appear in more than one edition.

For a full rebuild, use the Debian 13 toolchain in the [release workflow](../.github/workflows/research-release.yml), with the packages needed by the source files. From the project root run

```sh
python3 scripts/reproduce_release.py --all-manuscripts
```

This command compares the rebuilt PDF bytes and runs the companion programs named `verify.py` and `check_*.py` in manuscript directories. Project-specific tests, such as the [symbolic checks](research-notes/five-constructions/#reproduce) and [walk enumeration](research-notes/lattice-bridges/#reproduce-the-checks), have their own instructions. The [Lean guide](../lean/README.md) and the [standalone projects](../#selected-papers) describe the separate formal checks.

### Dating and citing a paper

Use the first draft date when the manuscript records it. When the only evidence is a dated PDF, retain the label “Original PDF archived”. Reserve “Revised” for a manuscript revision. Use “Archive edition” for changes to presentation, packaging or typesetting. The CSV keeps both date types. A Git commit records a version of a file and may be later than the mathematical work.

For an individual paper, cite its title, byline and version, and preserve the stated model contributions. On GitHub press **Y** while viewing a file to obtain a link to its exact commit. A new version can add corollaries outside a linked Lean development. Cite a formal result with the corresponding declaration and proof commit.

### Adding working papers

Place working papers and partial results in `docs/research-notes/<project>/`. Include a guide with the original source, precise hypotheses, result, limitations and reproducible checks. Add a link in the [subject directory](research-notes/README.md) and cross-reference the correct [ProofAtlas edition](https://github.com/VictorLiwentao/proofatlas-research-notes) where applicable. Give a PDF and its TeX source the same base name. After updating catalogue sources and project manifests, run `python3 scripts/build_library.py` and check both indexes before committing.
