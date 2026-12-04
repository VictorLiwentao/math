# Frucht's theorem and weak forms of anti-foundation

Wentao Li · Prepared with assistance from OpenAI Codex

[Proof (PDF)](frucht-and-weak-antifoundation.pdf) · [LaTeX](frucht-and-weak-antifoundation.tex) · [BibTeX](https://raw.githubusercontent.com/VictorLiwentao/solved-problems/main/results/set-theory/frucht-and-weak-antifoundation/citation.bib)

Over ZF without Foundation, Frucht's theorem is equivalent to all three weak representation principles CWFAFA₂, WFAFA₂ and WFAFA′₂.

**Original question.** Junhong Chen and Daheng Ju, 2026. [§§7–8, the three implications in the second open question](https://arxiv.org/abs/2607.23891v2)

## Argument

A single application of Frucht's theorem supplies a rigid graph containing a copy of the target vertex set. Finite expressions over that graph give distinct labels for every vertex that can arise later. These labels make Chen and Ju's graph expansion work without making a new choice at each stage.

## Status and significance

**Proof.** The PDF contains the written argument. Independent review is pending.

**Priority.** Independent priority review is pending. Chen and Ju provide the reverse chain, the graph expansion and the earlier global and dependent-choice bounds. The draft supplies reusable labels from one set-sized instance of Frucht's theorem.

**Significance · 76/100.** Identifies four previously distinguished principles and answers three published implication questions with one construction. The equivalence concerns weak representations of non-well-founded sets. [Scoring benchmark](../../../docs/scores-and-sources.md)

## Formal statement and proof

The forward implication from graph representation to the weak rooted-graph principle. The equivalence uses Chen and Ju’s reverse implications. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/Statements/FifthResearchRelease.lean#L142) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/SolvedProblems/WeakFruchtConjecture.lean#L21) · [Release and verification](../../../docs/research-release-5.md)
