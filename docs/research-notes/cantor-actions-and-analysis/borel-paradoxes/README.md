# Realizing countable monoids by Borel equidecompositions

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit and literature](CHECKS.md) · [Finite checks](check.py)

**Three copies can fit into two even when two cannot fit into one.** Theorem A gives a negative answer to [Bernshteyn, Bowen and Weilacher, Question 7.7](https://arxiv.org/pdf/2606.11558v2#page=61). More generally any integer at least two can be the first number of copies that absorbs an extra copy. The partitions use finitely many pieces.

Theorem B realizes every countable commutative monoid whose algebraic preorder is antisymmetric. The representatives are clopen sets in a Cantor space with a free continuous action of the free group on two generators. Every comparison in the monoid works with clopen pieces, and even Borel pieces cannot produce an extra comparison among the representatives.

Section 3 converts the paths of a proposed injection to integers assigned to the occurrences in each relation. Section 4 uses overlapping intervals of integers to recover a sequence of actual relations, checking that every summand is available when needed.

The [minimal actions manuscript](../minimal-actions/paper.pdf) studies the clopen algebra. It addresses different questions and uses a separate proof.

## Reproduction

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The finite checks use Python 3.10+ and the standard library. This is a written proof without Lean formalization.
