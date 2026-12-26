# A binary finitary factor with full sparse tail

Wentao Li and ChatGPT (OpenAI) · December 26, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof checks and literature](CHECKS.md) · [Finite checks](check.py)

A single observed spin uses just **two** independent uniform labels. Yet an observer who keeps any positive fraction of the spins by independent sampling can recover **every original label** almost surely. The same decoder works if the observed spins are independently flipped with any fixed probability below one half.

This gives a counterexample to [Balázs Szegedy’s sparse-tail conjecture](https://arxiv.org/pdf/2406.09232v2#page=71) as formulated for **all infinite transitive graphs** by Galicza and Pete. The graph is the unlabelled grandparent graph. Each vertex can identify its parent from the local geometry, and each parent has two children. This asymmetry makes the graph nonunimodular. The general question for unimodular graphs remains open in this work.

The spin at a vertex copies one bit from a randomly selected ancestor. At the right depth, exponentially many descendants carry a slight common bias toward that bit. Lemma 1 shows how to average over separate branches without assuming independence of shared ancestors.

Theorem 1 also gives a deterministic sequence of observation sets whose spacing tends to infinity and which eventually leave every finite region. Section 4 gives a variant using one fair input bit per vertex. Section 5 explains why finite expected query count rules out this phenomenon on unimodular graphs.

This is a written proof. The finite checks exercise the graph geometry and decoding estimates.
