# Increasing weights and certificate support in union-closed families

Wentao Li and GPT-6.2 Astra (OpenAI) · December 10, 2026

**Combinatorics · Extremal set theory**

## Weighted equivalence

Tim Gowers asked in 2016 whether ordinary Frankl implies its version for arbitrary positive weights increasing with inclusion. A tensor construction turns a weighted counterexample into an ordinary one, establishing equivalence. The half-frequency conjecture remains open. **Significance estimate: 55/100** for answering a documented question about the strength of the conjecture. [Original question](https://gowers.wordpress.com/2016/01/21/frankls-union-closed-conjecture-a-possible-polymath-project/#comment-153641) · [Proof](proof.md#increasing-measures)

## Certificate support

A simultaneous certificate assigns weights to ground elements and must work for every nonempty upward-closed subfamily. For infinitely many ground sizes $n$, we construct a family with a uniform certificate for which every certificate must use at least $c n^{1/4}$ elements, for an absolute $c>0$. **Significance estimate: 43/100** for excluding all bounded-support certificates in this formulation. [Construction](proof.md#a-polynomial-size-construction)

[Paper (PDF)](frankl-weighted-equivalence.pdf) · [TeX](frankl-weighted-equivalence.tex) · [Full proof and sources](proof.md) · [Finite checks](verify.py)

Both results have written proofs. The Python script checks finite examples. Lean coverage: none.
