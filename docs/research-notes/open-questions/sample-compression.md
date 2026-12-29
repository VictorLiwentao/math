# Sample compression and a vote over restrictions

[Open questions](./) · [Question 199, December 24 release](https://www.proofatlas.ai/open-problems/#problem-sample-compression-conjecture-linear-size-in-vc-dimension)

Can every binary class of VC dimension $d$ compress a realizable sample using $O(d)$ labeled examples and $O(d)$ additional bits? The decoder may return a hypothesis outside the class. The following sufficient condition isolates one obstacle in a voting approach.

## The missing condition

Let $S$ be a finite set of inputs with labels $y$ realized by a hypothesis in $C$. Fix $W\subseteq S$ of size $m$. Split $C$ into cells by agreement on $W$. For a nonempty cell $a$, put

$$E_a=\{x\in S:\text{ some } h\in a\text{ has }h(x)\ne y(x)\}.$$

Suppose there is a distribution on these cells for which every point belongs to $E_a$ with probability at most $1/4$. If one can always do this with $m=O(d)$, linear compression follows. Here both the choice of $W$ and the distribution may depend on the whole labeled sample.

## Why this would suffice

Fix a representative in each cell by a convention shared by encoder and decoder, using only $C,W$ and the cell pattern. Start the at most $2^m$ representatives with unit weights. If the majority vote errs on a sample point, halve the weight of each representative wrong there. Break ties deterministically. The total weight falls by a factor at most $3/4$ at each step.

After $t$ steps the expected number of mistakes by a representative drawn from the hypothesized distribution is at most $t/4$. Some representative therefore has weight at least $2^{-t/4}$. Consequently

$$2^{-t/4}\le 2^m(3/4)^t,\qquad
t\le \frac{m}{\log_2(4/3)-1/4}.$$

The denominator is positive. Thus the procedure ends after $O(m)$ updates with a consistent vote. The encoder sends the union of $W$ and the distinct update examples, together with membership flags and update multiplicities in unary. A fixed order on the input space specifies the order of the flags. The total cost is $O(m)$ examples and bits, since the multiplicities sum to $t$. Reweighting commutes, so the decoder needs no chronology or distribution. When $m=0$ the condition already forces the single representative to be correct.

## Where the argument stops

For a fixed $W$, finite minimax makes the condition equivalent to requiring that for every probability law on $S$ there exists a cell whose error set has mass at most $1/4$. A bound on disagreement *within* a cell cannot guarantee this. A unanimous cell can have a forced wrong label. Even the class of two constant functions on one point has two singleton cells after querying that point, and one of those cells is wrong. This example distinguishes the two types of error without refuting the condition.

The missing step is to obtain a common $W$ of linear size. Allowing a new $W$ for each law changes the order of the quantifiers.

## Reading

- [Problem formulation](https://arxiv.org/abs/2410.13012)
- [Cai et al., *Near-Quadratic Sample Compression for All VC Classes*](https://arxiv.org/abs/2611.25011)
- [Zhou, Rong and Lin, *Length-Sensitive Sample Compression for Finite VC Classes*](https://arxiv.org/abs/2612.25653)
