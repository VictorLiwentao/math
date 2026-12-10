# Two exact book Ramsey numbers

The constructions give **R(B₁₀₂, B₁₀₃) = 411** and **R(B₁₈₂, B₁₈₃) = 731**. A book with *k* pages consists of *k* triangles sharing one edge. The proof supplies explicit two-colorings on 410 and 730 vertices and derives the matching upper bounds. [Proof (PDF)](book-ramsey-constructions.pdf) · [LaTeX source](book-ramsey-constructions.tex)

| Input | Coloring | Pairs checked | Maximum red pages | Maximum blue pages |
|---|---|---:|---:|---:|
| 103 | [410 vertices](coloring-n103.txt) | 83,845 | 101 | 102 |
| 183 | [730 vertices](coloring-n183.txt) | 266,085 | 181 | 182 |

## Verify the colorings

Run the following with Python 3.10 or later. The verifier reads the two files, checks every unordered pair, and compares each coloring with the explicit construction.

```sh
python3 book-ramsey-certificates.py
```

Each file contains one bit per unordered pair. The order starts with (0,1), (0,2), (1,2), (0,3), (1,3), (2,3). One denotes red and zero denotes blue.

Chung and Wesley listed both cases as unknown in Appendix A in October 2026. Epoch asks for a construction for every positive integer. The results here settle the two specified inputs. [Chung and Wesley](https://arxiv.org/abs/2610.36522) · [Epoch problem](https://epoch.ai/frontiermath/open-problems/ramsey-book-graphs)
