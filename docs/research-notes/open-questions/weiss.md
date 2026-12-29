# Why pointwise high probability does not give a Borel exhaustion

[Open questions](./) · [Question 328, December 24 release](https://www.proofatlas.ai/open-problems/#problem-weiss-s-hyperfiniteness-question-for-countable-amenable-group-actions)

Weiss asks whether the orbit relation of every Borel action of a countable amenable group is hyperfinite. This would mean that the relation is the union of an increasing sequence of Borel equivalence relations whose classes are finite.

## The quantifier in the partition argument

Let $P_n$ be Borel equivalence relations with finite classes contained in the orbit relation $E$. They need not be increasing. If every pair in $E$ lies in $P_n$ for all sufficiently large $n$, put

$$F_m=\bigcap_{n\ge m}P_n.$$

Then $F_m$ is Borel and has finite classes because it is contained in $P_m$. The $F_m$ increase to $E$. It would even suffice to have eventual agreement on each edge of a generating graph, by taking the maximum of the finitely many thresholds along a path.

Now suppose we have random choices of partitions with a summable probability of failure for each fixed edge. Borel–Cantelli gives eventual agreement almost surely for a given edge. This works simultaneously on any prescribed countable set of edges. For a fixed probability measure on the vertex space, integration and countability of the acting group similarly give a choice working almost everywhere.

The all-points conclusion does not follow from this probability calculation. To see the logical gap, pair the two copies of each $x$ in $[0,1]\times\{0,1\}$. Draw a single uniform real $u$. At every stage partition all pairs together except the pair above $u$, which is split into singletons. Each fixed pair fails with probability zero, yet every draw misses a pair forever. The example itself has finite classes, so it only tests the inference from random schedules.

## The open step

A successful schedule must work simultaneously on all orbits and preserve Borel measurability. [Elek and Timár](https://arxiv.org/abs/2408.12565) discuss the uniform probabilistic setting. See also [Marks, *Measurable Graph Combinatorics*](https://math.berkeley.edu/~marks/papers/measurable_graph_comb.pdf). The related [note on unions of hyperfinite relations](../hyperfinite-unions/) controls gaps between failures, which is weaker than eventual agreement.
