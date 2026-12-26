# Pure infiniteness of crossed products by Powers groups and a clopen counterexample

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof checks and sources](CHECKS.md) · [Finite tests](check.py)

**Proposed negative answer to [Kwaśniewski, Meyer and Prasad, Remark 6.3](https://arxiv.org/pdf/2502.17190v3#page=37).** Even when a group acts freely and minimally on the Cantor set, its reduced crossed product can be purely infinite while a nonempty clopen set cannot accommodate two disjoint copies of itself by clopen translations.

The analytic result holds for every minimal action of a countable Powers group on a compact Hausdorff space. In the absence of an invariant probability, every nonzero positive element can be compressed to the identity. The proof assigns continuous weights to group elements and combines them using a Fourier matrix. It works even when some group elements fix open sets.

The counterexample combines this theorem with the [previous free Cantor construction](https://github.com/VictorLiwentao/math/tree/8a20f16a1d3d43f2f473f57c1030d22443231fd8/docs/research-notes/cantor-actions-and-analysis/minimal-actions). Section 4 includes its details. The separate problem of constructing a mixed crossed product remains outside this result.

Run `python3 check.py` for finite diagnostics. Compile `paper.tex` twice with pdfLaTeX. This is a written argument. There is no Lean certificate.
