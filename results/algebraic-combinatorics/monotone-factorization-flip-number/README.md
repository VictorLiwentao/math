# A word formula for the flip number of a monotone factorization

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

The flip number is the count of prefixes for which a specified orbit maximum is even. Every summand can be evaluated independently from the transposition word, including for disconnected factorizations.

[Proof (PDF)](monotone-factorization-flip-number.pdf) · [LaTeX](monotone-factorization-flip-number.tex) · [Cite](citation.bib)

Original question, Xavier Coulter and Norman Do (2025), Remark 4.10. [Source](https://arxiv.org/abs/2506.04002)

The upper label of each transposition has negative charge. The parity of a single orbit maximum supplies the charge at its other endpoint. [Original weight convention and question](https://arxiv.org/abs/2506.04002) · [Check against the original rule](verify.py)

**Significance estimate 54/100.** Provides the direct formula requested in Remark 4.10. It reorganizes the authors’ charge rule and gives a parallel evaluation; the enumerated Hurwitz numbers themselves are known. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/MonotoneFlipWord.lean). Independent mathematical review and priority confirmation are pending.
