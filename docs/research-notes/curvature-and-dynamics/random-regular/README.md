# Random regular graphs are not super-expanders

Wentao Li and ChatGPT (OpenAI) · December 26, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof checks and prior work](CHECKS.md) · [Finite tests](check.py)

Mendel and Naor asked whether random 3-regular graphs are super-expanders with positive probability. This is the question immediately **after** Question 2.4 on [page 12](https://arxiv.org/pdf/1306.5434v2#page=12).

**Answer in this manuscript.** No. For each fixed degree at least three, one common uniformly convex Banach space witnesses a quadratic Poincaré constant growing at least as fast as $(\log\log n)^{1/5}$ up to a degree-dependent factor, with failure probability $O_d(n^{-3/2})$. Almost surely the entire sequence of connected graphs admits a coarse embedding in that space, regardless of coupling across orders.

The proof uses a distribution of connected spanning subgraphs with large girth and expected stretch at most seven. The appendix adapts [Hamad's high-girth construction](https://hexagonmath.org/2612.02179v2). The introduction explains how earlier results can be combined for a weaker probability estimate.

This is a written mathematical argument. The Python checks concern the deletion lemma only. No Lean formalization is included.

