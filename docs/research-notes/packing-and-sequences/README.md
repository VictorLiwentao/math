# Four questions in causal inference, packing and random sequences

Research notes for Wentao Li · December 24, 2026 · Prepared by ChatGPT (OpenAI)

[Original questions and sources](targets.json) · [Proof audit](AUDIT.md)

The ranking numbers follow the [ProofAtlas release published at 08:33 UTC on December 24](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json). Its edition date is December 23. The archived question texts and stable links in this folder identify the targets independently of later rank changes.

| Paper | Main mathematical result | What to check first |
|---|---|---|
| [485 · Hierarchical causal models](identification.pdf) | A fixed seven-node graph with a complete test for a given policy. Deciding that test for a fixed family on a countable domain is co-r.e.-complete. | Theorem 2.1 and the two models giving equation (2.3). The interpretation of “method” matters. |
| [473 · Tammes problem](tammes.pdf) | An algebraic rule for every N, including an optimizing configuration, with a linear exponent in the bit bound. | Sections 3 and 4. All coordinates have to come from the same limiting branch. |
| [446 · Tetrahedron packing](tetrahedra.pdf) | A transfer-matrix series for the supremum and one computable packing with optimal density and a surface-order error. | Section 4. The period of the replacement region stays fixed while the background period increases. |
| [467 · Chvátal–Sankoff constant](subsequences.pdf) | An absolutely convergent integral of an entire series of cycle corrections, with explicit truncation error for every finite alphabet. | Sections 2 and 4. Group coefficients before integrating. |

These are proposed arguments. No paper in this folder has been formalized in Lean. The four scope assessments are in [AUDIT.md](AUDIT.md). None of these drafts is a claim of first solution, an independent review or a change to the ProofAtlas ranking.

The [countable identification paper](../hierarchical-causal-models/countable-rules/) treats a broader policy class. See [Sun](https://hexagonmath.org/2612.07836v1) for related prior work.

## Reproduce the checks

Python 3.12.14, SymPy 1.14.0 for the geometry checks, pypdf 6.21.4 for the collection. The other two checkers use the standard library. Run in an unpacked copy of this directory.

~~~sh
sha256sum -c SHA256SUMS
python3 check_identification.py > observed-id.log
diff -u identification-check.txt observed-id.log
python3 check_geometry.py > observed-geometry.txt
diff -u geometry.txt observed-geometry.txt
python3 check_subsequences.py > observed-lcs.log
diff -u subsequences-check.txt observed-lcs.log
~~~

## Rebuild the papers

The individual PDFs use pdfLaTeX with the packages listed in style.tex and overview.tex. Each paper is self-contained except for the shared preamble. Use the table above to open each paper separately.

~~~sh
sh build.sh
~~~

The SHA-256 list covers the distributed files. Local TeX installations can produce different PDF bytes.
