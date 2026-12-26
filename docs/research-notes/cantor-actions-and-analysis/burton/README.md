# A binary random field with independent half-spaces and full tail

Wentao Li and ChatGPT (OpenAI) · December 26, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Source and proof checks](CHECKS.md) · [Finite tests](check.py)

Erase any finite region of the field and the remaining bits almost surely reveal exactly what was erased. Yet omitting one entire row leaves the two sides independent. The same holds for any column.

This answers [Robert Burton’s question, recorded as Question 10 in Bradley’s survey](https://arxiv.org/pdf/math/0511078#page=30), in every dimension at least two. Two states suffice. The construction also permits any fixed order of independence and entropy per site arbitrarily close to one bit. Corollary 5.1 gives full support as well. In that version every finite arrangement is possible, so only observations extending arbitrarily far can recover a hidden bit with certainty.

The main step is Lemma 4.1. Every combination of the chosen parity equations meeting a missing line has a bit on that line whose flip cancels the corresponding term while preserving the choice of equations. The last section recovers each hidden bit using equations that can be detected from outside the erased region.

This is a written proof. The finite tests do not certify the infinite construction.

