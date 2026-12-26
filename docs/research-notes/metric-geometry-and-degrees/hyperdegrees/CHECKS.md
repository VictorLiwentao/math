# Scope and verification notes

## Statement

[Lutz and Siskind, §7, Question 1](https://arxiv.org/pdf/2305.19646v3#page=43) asks “Does part 1 of Martin’s Conjecture hold for all order-preserving functions on the hyperarithmetic degrees?” The question and the contrast with arithmetic degrees appear in [§6.1](https://arxiv.org/pdf/2305.19646v3#page=38). Their paper appeared in [JAMS 38 (2025), 319–367](https://doi.org/10.1090/jams/1046).

Theorem A answers this question under ZF with the axiom of determinacy. In the version phrased for functions on reals, a hyperarithmetic-invariant function induces a map on the quotient. The argument treats all maps on that quotient satisfying the order hypothesis. The stronger mixed statement in Theorem B uses Turing order on inputs and hyperarithmetic order on outputs. Applying it to the composite with the natural projection gives Theorem A because every hyperdegree above the base has a representative Turing-computing the base.

## What the proof uses

- [Lutz, §2.1](https://arxiv.org/pdf/2306.05746v2#page=2) gives the jump hierarchy convention and Kleene’s characterization used in Section 2. His [Theorem 1.2](https://doi.org/10.1142/S0219061324500156) handles functions regressive in the hyperarithmetic degrees. An order-preserving map can have output incomparable with its input a priori.
- The perfect set argument in Lemma 4.1 uses the game from the proof of Lutz and Siskind’s Theorem 4.12, with the output real as the coordinate to be split. A countable range is impossible unless a countable join realizes a greatest value and the map stabilizes above it.
- [Crone, Fishman, Jackson, Schuerger and Simmons, Theorem 5.7](https://arxiv.org/pdf/1910.11181v1#page=16) supplies a continuous choice on a large closed set for a relation of full domain under determinacy of the unfolded measure game. Binary sequences form a closed subspace of the allowed witness space. A separate application for each fixed base suffices.
- [Steifer, §3](https://arxiv.org/abs/2612.13960v1), [Kjos-Hanssen](https://github.com/bjoernkjoshanssen/martin/tree/1d5f4e90c817d68f1bb496a51b6c5e58f2acfbcd/palomar/random-slice) and [Liu, §§2.3–2.4](https://arxiv.org/abs/2612.38576v2) are the sources of the recent random coding approach for Turing equivalence. We prove the shift estimate directly. We adapt the paired row flips to a decoder which must handle hyperarithmetic equivalence of the outputs.

## Points to check in the argument

1. The failure witness in Lemma 2.1 can omit well-foundedness checks on the earlier steps because a genuinely successful run forces each of those orders to be well-founded. Induction on the finite transcript gives uniqueness along a successful run. An actual failure is witnessed using the genuine history before the first failure.
2. The number of trees at a fixed depth is finite and the list is effective. One real can witness that every tree fails. A tree certifying zero intersects every tree certifying one in a leaf, which makes simultaneous certificates impossible. The two complementary predicates are lightface coanalytic in the initial pair and fixed finite data.
3. The injected label need not have a computable inverse. Compactness gives a finite table for each of the finitely many clopen questions the decoder asks. The tables are fixed before varying depth. Their codes are natural numbers, so they put no real parameter into the reduction.
4. Only transitions inside the surviving set are guaranteed to be correct. Each point has more than seven eighths of its successors there. A pair thus retains more than three quarters of the common letters. No assumption about the success or failure of the other computations is used.
5. The xor of each leaf’s two observations is the same bit of the base, since the shifts increase the row index by one per letter and use the same column permutation. The two initial observations have the same hyperdegree as the output because the base computes the row mask and both inputs are in the large closed set.
6. The almost sure assertion only concerns the base and its output. Finite changes of the random real leave that assertion unchanged. Determinacy gives measurability, also for the product events used to recover the whole input. No measurable choice of the individual decoders across bases is required.

## Priority and tests

Searches through December 26, 2026 UTC included arXiv, DataCite and Crossref records on Martin’s conjecture, order-preserving functions, hyperdegrees and hyperarithmetic degrees. GitHub repository and README searches, the Kjos-Hanssen project and Hexagon searches for hyperarithmetic, hyperdegrees and Martin’s conjecture were also checked. The [earlier project note on Turing degrees](https://github.com/VictorLiwentao/proofatlas-research-notes/blob/1c8e1ea5fd44f5d9b8263310010ef87c58eca48e/problems/327/notes/research.md) concerns a different conditional result. No earlier answer to Question 1 was found in the sources searched. Work simultaneous with the recent Turing degree results could be missing from the indexes.

The script verifies the pruning constants by exact rational arithmetic. It tests every assignment of undefined, zero or one to the nine leaves of a ternary tree of depth two, including all pairs of minimal majority trees. It also checks 23,296 instances of the row identity. These are finite tests. They do not verify the facts about determinacy, measure theory or effective descriptive set theory.
