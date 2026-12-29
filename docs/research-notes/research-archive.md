# Working papers · December 14–26, 2026

[Research library](./) · [Open questions](open-questions/) · [Next collection](2026-12-27-28/) · [ProofAtlas editions](https://github.com/VictorLiwentao/proofatlas-research-notes)

Fourteen manuscripts from earlier investigations appear here in archive editions dated December 29. The first date on each paper records the draft. Each project links its source, original questions and any computational checks. These are written arguments. Some give alternative approaches to known results or isolate a difficulty in an open problem.

## Combinatorics and discrete geometry

| Paper | Main step | Scope and supporting files |
| --- | --- | --- |
| [Five constructions](five-constructions/constructions.pdf) | One collection covers Kazhdan–Lusztig masks, Kronecker coefficients, deletion channels, site percolation and Grothendieck rounding. | [Guide to the five claims](five-constructions/) includes earlier constructions, limits on the algorithms and six test programs. |
| [Tammes problem](packing-and-sequences/tammes.pdf) | Track a single algebraic branch to recover the coordinates of an optimizing spherical code. | [Complexity and audit](packing-and-sequences/AUDIT.md) for the general algorithm. |
| [Tetrahedron packing](packing-and-sequences/tetrahedra.pdf) | Use transfer matrices for the density and a sequence of replacements for an infinite packing. | [Packing argument](packing-and-sequences/) gives a series, without identifying an optimal periodic arrangement. |
| [Degree and diameter](degree-diameter/paper.pdf) | Walk moments enforce consistency of the neighbor lists across routes. | [Reconstruction and enumeration](degree-diameter/) for graphs and digraphs. Direct finite search was already possible. |

## Probability and random structures

| Paper | Main step | Scope and supporting files |
| --- | --- | --- |
| [Interlaced mixing](interlaced-mixing/paper.pdf) | On a long arithmetic progression, small common biases dominate the noise even as dependence across a time cut decays. | [Revised paper](https://github.com/VictorLiwentao/interlaced-mixing/blob/main/paper/paper.pdf) · [Bradley’s Question 2](interlaced-mixing/) for general stationary binary sequences. The Markov-chain case is separate. |
| [Exchangeable online matching](exchangeable-matching/paper.pdf) | Characterize how closely the degree law must approach its limiting form near the worst ratio. | [Model and earlier work](exchangeable-matching/). The argument requires exchangeability and does not address arbitrary graphs arriving in random order. |
| [Chvátal–Sankoff constant](packing-and-sequences/subsequences.pdf) | Group corrections by cycles before integrating the series for the longest common subsequence constant. | [Truncation and checks](packing-and-sequences/) for each finite alphabet. |
| [Bridge polynomials](lattice-bridges/bridge-bounds.pdf) | Cut walks at parallel lines to bound the square-lattice connective constant from above and below. | [Finite bounds and conditional refinement](lattice-bridges/). The sharper rate uses an external subpath estimate requiring justification. |
| [Square-lattice integral](square-lattice-integral/square-lattice-integral.pdf) | Encode the edge constraints in oscillatory factors in a six-variable integral. | [Truncation and limits](square-lattice-integral/). This represents the constant without an efficient numerical evaluation. |

## Analysis and nonlinear geometry

| Paper | Main step | Scope and supporting files |
| --- | --- | --- |
| [Erdős similarity](lattice-bridges/similarity.pdf) | Construct dilations defeating countably many periodic separation tests. | [Obstruction to the method](lattice-bridges/). The conjecture remains open in this setting. |
| [Johnson graph obstruction](lp-separation/snowflakes/johnson.pdf) | Test embeddings of nonatomic Lebesgue spaces on successive vertices of Johnson graphs. | [Exponent range](lp-separation/snowflakes/#johnson-graphs) and [companion paper](lp-separation/). |
| [Snowflake exponents](lp-separation/snowflakes/snowflake.pdf) | Gaussian replacement yields quantitative finite-dimensional estimates. | [Comparison with S. Li](lp-separation/snowflakes/#snowflake-exponents), who also proves uniqueness. |

## Causal inference

| Paper | Main step | Scope and supporting files |
| --- | --- | --- |
| [Policy-specific identification](packing-and-sequences/identification.pdf) | Encode an undecidable test on a fixed seven-node graph with a countable domain. | [Graph and conventions](packing-and-sequences/). The quantifier over policies matters. |
| [Countable proof rules](hierarchical-causal-models/countable-rules/paper.pdf) | Allow countably many premises and transfinite stages in an identification rule. | [Comparison with Sun](hierarchical-causal-models/countable-rules/). A terminating algorithm requires more. |

For three approaches that have yet to produce a complete argument, see [sample compression](open-questions/sample-compression.md), [filling area](open-questions/filling-area.md) and [Weiss’s question](open-questions/weiss.md).
