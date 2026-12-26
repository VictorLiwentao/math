# Scope and audit

## Source question

[Lutz and Siskind, §7, Question 4](https://arxiv.org/pdf/2305.19646v3#page=43) asks whether any distinct ultrafilter on the Turing degrees is weakly Rudin–Keisler equivalent to the Martin measure. [Definition 5.12](https://arxiv.org/pdf/2305.19646v3#page=32) uses two maps giving mutual reducibility. They need not be inverses. Theorem A in this note rules out precisely that possibility. The original paper appeared in [JAMS 38 (2025), 319–367](https://doi.org/10.1090/jams/1046).

## Dependencies and comparison with recent work

- [Crone, Fishman, Jackson, Schuerger and Simmons, Theorem 5.7](https://arxiv.org/pdf/1910.11181v1#page=16) gives a continuous local selector on a large closed set for a relation of full domain assuming determinacy of the unfolded measure game. Our use only requires positive measure. It applies separately at each base, with no joint selector.
- [Steifer](https://arxiv.org/abs/2612.13960v1) established range cofinality for countable-to-one Borel maps preserving Turing equivalence. [Kjos-Hanssen](https://github.com/bjoernkjoshanssen/martin/tree/1d5f4e90c817d68f1bb496a51b6c5e58f2acfbcd) gives a random-slice theorem for all Borel maps preserving Turing equivalence. We use its zero-base case. [Liu, Theorem 1.2 and §2](https://arxiv.org/pdf/2612.38576v2#page=2) supplies a written proof, with attribution to Kjos-Hanssen.
- The games are adaptations of [Liu, §§3–4](https://arxiv.org/pdf/2612.38576v2#page=20). The interval game there bounds functions computable from a Borel homomorphism into eventual equality. Here the payoff ranges over an arbitrary countable family assigned to a degree, and no lift to reals is given. The argument from Theorem B to Theorem A uses preservation of this property under all further pushforwards.
- With global real uniformization, Lutz–Siskind Theorem 3.4 and the December results already suggest a short argument. If the composite preserves Martin measure it dominates the identity on a cone, so the first factor has countable fibers there. The main extra issue in ZF with determinacy alone is that a map on the quotient need not come equipped with a single global lift.
- The earlier [research note](https://github.com/VictorLiwentao/proofatlas-research-notes/blob/1c8e1ea5fd44f5d9b8263310010ef87c58eca48e/problems/327/notes/research.md) on Martin’s conjecture used positive-measure saturation for maps on reals with additional hypotheses. It does not establish this quotient theorem.

## Proof checks

1. The set of all degrees at which domination holds is a subset of the quotient, so the cone dichotomy applies directly. A failure of domination on every cone gives uniform failure on one cone.
2. The selector on a positive-measure closed set is only local. Searching Turing programs makes a Borel selector into this set on its saturation, which is conull by finite-change invariance. Off this saturation use a fixed value.
3. The dominance alternative applied at both r and r XOR a would compute a and r from the same output. The join with a has the same degree at both inputs.
4. Fixing alternate bits of II’s moves makes the degree of the join equal to the degree of II’s real against a fixed strategy for I. The free bits supply a summable bound after taking the union over earlier indices. Only the single countable family at the almost sure output is used.
5. The table of least thresholds need not be computable from the winning strategy. The final cone includes both codes. The interval endpoint at step k is chosen using the other play’s current history. The cutoff for stage n depends only on the first n+1 input bits.
6. Countability of each individual family suffices. The eventual cutoff can vary with the family member. The dominating function is common to the whole cone.

## Literature search

As of December 26, 2026 UTC, the search covered the primary texts above, arXiv and DataCite records on Turing equivalence and the Martin measure, GitHub README searches on Lutz, Siskind, Martin measure and Rudin–Keisler equivalence, and Hexagon queries for “Rudin-Keisler”, “Martin measure” and “Turing degrees”. I found the recent measure and countable-fiber results but no earlier explicit answer to Question 4 in those sources. This search cannot exclude uncatalogued or simultaneous work. The short deduction under stronger hypotheses is a reason for caution about priority.

## Finite checks

The standard-library script exhausts all response tables on ordered offers of two distinct points out of four, checks the free-bit calculation and geometric series, and tests the endpoint schedule against several history-dependent threshold rules. The finite checks cannot verify determinacy, measure uniformization or the infinite conclusion.
