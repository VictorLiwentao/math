# Sharp breakdown thresholds for metric lens medians

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

The sharp universal population contamination threshold is (5 − √21)/2 for closed lenses and 1 − √3/2 for open lenses with tie-free clean triangles. Both extremes can be approached with atomless clean data.

[Proof (PDF)](lens-median-breakdown.pdf) · [LaTeX](lens-median-breakdown.tex) · [Cite](citation.bib)

Original question, Vida Zamanifarizhandi and Joni Virta (2024), Section 2, robustness of metric lens depth. [Source](https://arxiv.org/abs/2411.11580)

**Significance estimate 77/100.** Identifies exact robustness limits in general metric spaces and quantifies the cost of boundary ties. Euclidean sample breakdown had been studied previously. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/LensMedianBreakdown.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

The universal escape infima for open and closed lenses, with the tie assumption on open lenses, and their sharpness. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/Statements/FifthResearchRelease.lean#L78) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/SolvedProblems/LensMedianBreakdown.lean#L98) · [Release and verification](../../../docs/research-release-5.md)
