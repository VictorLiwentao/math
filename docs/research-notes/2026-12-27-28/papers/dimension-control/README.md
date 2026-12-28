# Prescribing the diameter needed for asymptotic dimension one

Wentao Li and Codex (OpenAI) · December 27, 2026

[Full paper](paper.pdf) · [TeX source](paper.tex) · [Checks](CHECKS.md)

In a finitely generated group of asymptotic dimension one, two colors suffice at every scale if pieces of any finite diameter are allowed. We give an example where, under any fixed exponential diameter bound, the **minimum** color count grows exponentially. Theorem A gives a two-sided prescription for the diameter needed even when the color budget ranges from two to exponentially many.

This answers Questions 1.7 and 1.8 of [Dranishnikov and Sapir, revised preprint, p. 4](https://arxiv.org/pdf/1008.3868v4#page=4). Section 4 explains why the negative answer to 1.7 also follows from an earlier theorem of Brieussel and Zheng. The exponential lower bound and matching diameter control are the main claims here. The proof is written mathematics. No claim of a Lean formalization, priority or publication is made.

To build, install a standard TeX Live distribution with AMS packages, Latin Modern, TikZ and microtype. Run in this folder

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
python3 check.py
```
