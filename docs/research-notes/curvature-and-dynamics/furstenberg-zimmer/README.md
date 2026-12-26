# Recovering well-founded trees from a Furstenberg–Zimmer tower

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](CHECKS.md) · [Finite checks](check.py)

**Proposed affirmative answer to [Avigad and Towsner’s question, recorded as Question 19 by Montalbán](https://math.berkeley.edu/~antonio/papers/questionsRM.pdf#page=8).** Over ACA₀ the Furstenberg–Zimmer structure theorem for ergodic systems implies Π¹₁ comprehension.

One skew product encodes an entire sequence of trees. Any witnessing tower ends at a factor whose conditional expectations distinguish well-founded trees from trees with infinite paths. The proof uses the tower with compact successor extensions and terminal relative weak mixing in Avigad’s formulation. Sections 1–5 prove the reversal. Section 6 describes the canonical tower separately in classical mathematics.

Avigad’s 2009 paper printed an equivalence. Montalbán’s later note records Avigad’s clarification that the direction proved here remained open.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checks use Python 3.10+ with the standard library. This is a written argument in reverse mathematics, with no mechanized proof.
