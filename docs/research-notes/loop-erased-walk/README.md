# A certified expansion for the growth exponent of three-dimensional loop-erased random walk

Wentao Li and ChatGPT (OpenAI) · Research draft · December 25, 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Verification notes](verification.md) · [Exact checks](check.py) · [Problem record](target.json) · [BibTeX](citation.bib)

On the cubic lattice, erase each loop as the walk creates it. Stop at distance n from the start. How fast does the expected number of surviving steps grow? Its exponent β also gives the almost sure Hausdorff dimension of the limiting curve.

## Proposed answer

The paper gives two formulas for the same real number. Theorem 1.1 bounds β from below and above with probabilities of two experiments on a single annulus. Section 6 turns the bounds into a terminating search for a series with digits in {0, 1, 2}. The truncation error after k digits is less than 2⁻ᵏ. Section 7 gives a fixed series with nonnegative terms and a computable bound on the remainder.

The paper addresses “exact” in the sense of a computable real. It supplies no simplified closed form, practical algorithm for numerical evaluation or new decimal estimate. [Li and Shiraishi's 2018 estimate](https://arxiv.org/abs/1807.00541) already implies the existence of a machine for approximating β if suitable constants are hard-coded. Here the search takes no unknown constants as input.

## Where to read the proof

- [Section 2](effective.tex) derives explicit bounds for a near miss and uses the Brownian recovery theorem to compute the law of the limiting trace.
- [Sections 3–6](extraction.tex) give the two experiments, the last-visit comparison, the proof of their asymptotic order and the certified digit rule.
- [Section 7](series.tex) gives a canonical version independent of which certificates are discovered first.
- [Appendix](appendix.tex) explains the exact finite-state checks and their scope.

Run `sh build.sh` with pdfLaTeX and Python 3. No network access is needed. To run only the finite checks use `python3 check.py`. The program checks the path identity, its restriction inequality and numerical margins. The infinite-scale argument is a written proof. The program does not compute β.
