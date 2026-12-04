# No point need lie in half of the random diameter disks

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Two independent planar points determine a disk. For an explicit strongly log-concave density, the largest possible coverage probability of any point is exactly 97,199,999 / 194,400,000.

[Proof (PDF)](diameter-disk-selection.pdf) · [LaTeX](diameter-disk-selection.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

The origin uniquely maximizes coverage. A fifth angular harmonic lowers its coverage below one half, and derivative bounds keep every other point below it. The argument also gives finite point sets in general position. [Earlier finite selection bounds, §5.1](https://www.csa.iisc.ac.in/~gsat/papers/journal_selection_lemma.pdf)

Original question by Stanislav Nagy (2025), Problem 29, the first selection question for diameter balls. [Original source](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems_update.pdf)

**Significance estimate 83/100.** Disproves a universal geometric selection bound with an exact maximum, even for a smooth distribution close to Gaussian. The optimal universal constant remains unknown. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/DiskSelectionCounterexamples.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

The exact maximum is 1/2 minus 1/194400000, and the origin is its unique maximizer. [Read the statement](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/Statements/SecondResearchRelease.lean#L88) · [Open the proof](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/SolvedProblems/FifthHarmonicDiskSelection.lean#L42) · [Release and reproduction instructions](../../../docs/research-release-2.md)
