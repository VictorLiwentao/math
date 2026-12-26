# Proof audit and literature

## Exact question

[Fantato and Ferenczi, §5.4, p. 25](https://arxiv.org/pdf/2612.37423v1#page=25) ask whether the sphere of every uniformly curved Banach space admits a uniform embedding into Hilbert space. Their Corollary 5.10 gives bi-Hölder estimates under a power bound on Pisier’s modulus. The question immediately after Remark 5.11 asks for uniform embeddability without this rate. Their earlier question before Remark 5.11 concerns power decay itself.

Theorem A works for all real or complex uniformly curved spaces, without separability or a power bound. It supplies an explicit lower bound at every positive distance and a single 1/2-Hölder map on the entire closed ball. Corollary 1.1 gives a map into a Hilbert sphere. Neither result asserts a homeomorphism onto that sphere.

## Main checks

1. [Pisier, equation (2.2)](https://arxiv.org/pdf/0802.0476v5#page=13) gives a finite matrix characterization of the modulus. Its regular norm is the Euclidean operator norm after entrywise absolute values. A positive diagonal change of coordinates respects entrywise absolute values, so it works with the vertex masses in the proof. Scalar comparisons on real vectors suffice because real and imaginary energies add.
2. In Proposition 2.1 each unordered pair contributes once to the energy and twice to the vertex mass. The latter has total four. The masses control the weighted β-gradient and the pointwise α-Laplacian applied to the configuration. Dividing by the cost c is legitimate because scalar domination precludes α being identically zero and the configuration consists of distinct points.
3. The positive resolvent is a regular contraction. Its product with the β-gradient has regular norm at most √2 and scalar norm at most 1/(2√t). Normalize by √2 before applying the modulus. With t = 1/(8ε²), the normalized scalar norm is at most ε. If the β-pairs have lengths at least s, substituting c ≤ sε² and Δ_X(ε) ≤ s/8 in (2.1) would give an upper bound s/√2 for a quantity at least s.
4. The separation in Lemma 3.1 uses a closed convex cone and a compact box in a finite-dimensional vector space. The positive part of the separating functional is placed on the left of the scalar energy inequality. Its mass outside the set of distant pairs is discarded before normalizing. The pairwise upper bounds are on squared Hilbert distances. The lower bound is required on the distant pairs only.
5. Compactness supplies one positive semidefinite kernel for every fixed scale, including on nonseparable balls. The dyadic sum is necessary to get a single map valid at all scales. The squared weights sum to one. No extremizer in the definition of σ is needed.
6. Corollary 1.2 uses [Cheng–Wang–Zhang, Theorem A](https://arxiv.org/pdf/2610.06543v1#page=2) for real separable infinite-dimensional targets and [Kasparov–Yu, Definition 1.1 and Theorem 1.2](https://msp.org/gt/2012/16-3/gt-v16-n3-p14-p.pdf) for degree-one Property (H). These results are invoked only for this consequence. Neither is needed to answer the sphere question. The consequence requires a coarse embedding of the group into a uniformly curved space. It does not address the Novikov conjecture for arbitrary groups.

## Exact checks

Run `python3 check.py`. It performs 492 rational tests of the weighted resolvent inequalities. Three-vertex tests range over connected integer edge weights in {0,1,2} and probability weights in multiples of one third satisfying scalar domination. Four-vertex tests include α-weights up to 2³⁰⁰ on short edges. Exact elimination checks the operator inequalities on all scalar directions for each tested pair of weights. These calculations do not establish the separation or compactness argument.

## Prior work and search

The argument uses the convex duality approach to Hilbert embeddings of [Linial, London and Rabinovich](https://doi.org/10.1007/BF01200757) and is related to [Tessera’s Poincaré obstructions](https://arxiv.org/abs/0802.2541). [Cheng and Wang](https://arxiv.org/abs/2612.22918v2) give a counterexample for the larger class of superreflexive spaces. Kasparov and Yu’s [earlier coarse geometric Novikov theorem](https://arxiv.org/abs/math/0507599) concerns uniform convexity and a different assembly statement.

On December 26, 2026 UTC, searches included arXiv, DataCite, Hexagon and GitHub with combinations of “uniformly curved”, “Hilbert”, “Banach spaces”, “sphere”, “Fantato”, “Ferenczi”, “2612.37423”, “Pisier”, “Property (H)” and “Novikov”. The Fantato–Ferenczi preprint dated December 22 explicitly asks the question. No earlier general resolution was located in the sources checked. Searches cannot establish priority.
