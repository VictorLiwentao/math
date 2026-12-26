# A sharp connectivity bound for the pressing game

## What counts as one move

[Bixby, Flint and Miklós, Conjecture 6, p. 47](https://msp.org/involve/2016/9-1/involve-v9-n1-p03-s.pdf#page=8) define adjacency by longest common subsequence length at least m−4. The next paragraph explicitly allows up to four deletions AND up to four insertions. Theorem 7 of that paper establishes the stronger bound m−2 on paths.

[Cooper and Davis, Conjecture 1](https://arxiv.org/pdf/1502.07450#page=3) use the phrase “at most four deletions or insertions.” If read as four individual insertions and deletions combined, this gives a stronger assertion. The six-vertex graph on page 10 of the manuscript disproves that reading. It has exactly two successful sequences, 123456 and 563412, whose longest common subsequence has length two. It establishes the necessity of four under the original convention. The proof of sufficiency applies to every finite playable graph.

## Proof audit

* In Section 2 the pivot is chosen to minimize the number of vertices in nontrivial unmarked components after elimination. Simply maximizing degree fails on the all-black three-vertex path.
* The singular case in Section 3 cannot assume that all successful sequences have the same letters. The replacement rule uses the last pivot with nonzero coefficient in a row relation. The induction uses a common omitted vertex, preserving full rank. When deleting a member of a kernel support, every component that remains must meet the remaining support. A leaf of a minimal tree spanning the support therefore gives a connected deletion.
* In Section 4 the opposed endpoints must be distinct before minimizing the alternating block. The separate transposition argument treats the exception. In the distinct interior case minimality forces a column with just one nonzero entry. In the common interior case the attachment formulas force two unit vectors.
* In Section 5 the suffix quadratic form uses the restriction of the inverse and the transformed vector. Restriction and inversion generally do not commute. The final cut leaves at most one unmatched letter in addition to the three special labels.
* The sampling consequence supplies a reversible irreducible chain. It gives no rapid mixing estimate.

## Reproduction

Build with two runs of `pdflatex pressing.tex`. The source includes its own TikZ figure. Run `python3 verify_six.py --samples 170` using only the standard library. The deterministic portion covers all playable graphs on six vertices up to relabeling via 86,561 upper trapezoidal presentations, not 86,561 distinct graphs. It enumerates 3,418,169 successful order occurrences. All passed. The optional fixed-seed samples also passed for 170 presentations each on seven, eight and nine vertices. Neither part establishes the arbitrary-size theorem.

## Prior work

We checked the two published formulations above and searched for the conjecture, its name variants, pressing sequences and related binary matrix questions on arXiv, Crossref, DataCite, Hexagon and GitHub. The recent [Cooper–Liming–Whitlatch paper](https://arxiv.org/abs/2612.12450) and work on edge indifference study related questions about other fields. The [1/3–2/3 problem for pressing sequences](https://doi.org/10.5281/zenodo.24634314) concerns probabilities of pair orders. No earlier general resolution of the connectivity bound turned up. Index coverage is incomplete. The manuscript has not been externally reviewed or formally verified.
