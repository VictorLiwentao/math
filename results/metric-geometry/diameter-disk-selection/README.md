# No point need lie in half of the random diameter disks

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Two independent planar points determine a disk. For an explicit strongly log-concave density, the largest possible coverage probability of any point is exactly 97,199,999 / 194,400,000.

[Proof (PDF)](diameter-disk-selection.pdf) · [LaTeX](diameter-disk-selection.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

The origin uniquely maximizes coverage. A fifth angular harmonic lowers its coverage below one half, and derivative bounds keep every other point below it. The argument also gives finite point sets in general position. [Earlier finite selection bounds, §5.1](https://www.csa.iisc.ac.in/~gsat/papers/journal_selection_lemma.pdf)

Original question by Stanislav Nagy (2025), Problem 29, the first selection question for diameter balls. [Original source](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems_update.pdf)

**Significance estimate 83/100.** Disproves a universal geometric selection bound with an exact maximum, even for a smooth distribution close to Gaussian. The optimal universal constant remains unknown. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/DiskSelectionCounterexamples.lean). Independent mathematical review and priority confirmation are pending.
