# A complete purely 1-unrectifiable space with no nonconstant locally flat functions

**Wentao Li and Codex (OpenAI) · 28 December 2026**

A compact purely 1-unrectifiable space has enough locally flat 1-Lipschitz functions to recover every distance. We give a negative answer to the corresponding question for complete metric spaces. Our example is a closed bounded subset of ℓ₁ on which every locally flat real function is constant. Even a pointwise slope condition suffices. The construction uses a divergent series whose subseries of sum less than one describe the points, with a single extra point for total mass one.

# 1. The separation question

A metric space M is purely 1-unrectifiable if every Lipschitz map from a subset of the real line into M has image of one-dimensional Hausdorff measure zero. A Lipschitz function f on M is locally flat if

```math
 \lim_{r\downarrow 0}\operatorname{Lip}\big(f|_{B(x,r)}\big)=0
 \quad\text{for every }x\in M.
```

For compact purely 1-unrectifiable M, Aliaga, Gartland, Petitjean and Procházka proved that for all x,y in M and every positive ε there is such a function with Lipschitz constant at most one and f(y) − f(x) > d(x,y) − ε [1]. Question 2.7 in Aliaga's survey [2] asks whether the separation property persists beyond compact spaces.

**Theorem 1.** There is a closed bounded, connected, purely 1-unrectifiable subset M of ℓ₁ containing distinct points o and p with the following property. For every continuous function f from M into a metric space Y, the condition

```math
 \limsup_{\substack{y\to x\\ y\ne x}}
     \frac{d_Y(f(y),f(x))}{\|y-x\|_1}=0
       \qquad (x\in M\setminus\{o\})
 \tag{1}
```

implies that f is constant. In particular the locally flat Lipschitz functions fail to separate even a single pair of distinct points.

There are two features to reconcile. Away from o the coordinates will be binary after a locally bi-Lipschitz change of variables. This rules out rectifiable pieces. At the same time, every point other than o admits arbitrarily small steps that decrease a common height at a rate comparable to their length. One can therefore reach o with arbitrarily small variation under any map satisfying (1). The steps may visit infinitely many coordinates.

# 2. The space

For a subset A of the positive integers, set

```math
 u_A=(\mathbf1_A(j)/j)_{j\ge1},\qquad
 h(A)=\sum_{j\in A}\frac1j,\qquad s(A)=1-h(A).
```

Use only sets with h(A) < 1. In the space ℝ ⊕₁ ℓ₁, identified with ℓ₁, put

```math
 x_A=\big(s(A),s(A)u_A\big),\qquad
 M=\{x_A:h(A)<1\}\cup\{o\},\qquad o=0.
 \tag{2}
```

In particular p = x∅ = (1,0) has distance one from o. The first coordinate determines s(A), and dividing the second by it recovers u_A. We have

```math
 \|x_A\|_1=s(A)(1+h(A))\le 2s(A),
 \qquad
 \|x_A-x_B\|_1\le 3\|u_A-u_B\|_1.
 \tag{3}
```

For the second estimate, use the triangle inequality, the bound on the norms of the binary vectors, and the reverse triangle inequality for their norms.

**Lemma 2.** The set M is closed, bounded and separable. For every positive integer m, the portion of M with first coordinate at least 1/m is bi-Lipschitz equivalent to a subset of the binary vectors u_A in ℓ₁.

**Proof.** For first coordinates at least 1/m we have

```math
 s(A)\|u_A-u_B\|_1
 \le \|s(A)u_A-s(B)u_B\|_1+|s(A)-s(B)|
 \le \|x_A-x_B\|_1.
```

This and (3) give the claimed equivalence. The corresponding binary vectors form a closed subset of ℓ₁, since each coordinate lies in a fixed two-point set and the norm is bounded above by 1 − 1/m. Hence each of these portions is complete. A convergent sequence with positive limiting first coordinate eventually lies in one such portion. If its limiting first coordinate is zero, it converges to o by (3). Boundedness follows from (3), and separability is inherited from ℓ₁. □

For completeness, M is noncompact. One may take disjoint finite sets A with 1/3 ≤ h(A) ≤ 1/2, by summing consecutive terms of the harmonic series far enough out. The vectors u_A so obtained are pairwise at distance at least 2/3. Lemma 2 gives a separated sequence in M.

# 3. Pure unrectifiability

**Lemma 3.** A subset of ℓ₁ on which every coordinate takes at most two values is purely 1-unrectifiable.

**Proof.** Let g be an L-Lipschitz map into this subset, defined on D ⊂ ℝ. By countable subadditivity we may take D bounded. Extend to its closure K and interpolate linearly across the complementary intervals of K in its convex hull. The extension G is L-Lipschitz. Indeed, for two points in different gaps, split at the endpoints of the gaps lying between them and apply the original bound there. We may extend G constantly on the two outside rays. Empty or singleton domains are immediate.

The real coordinate functions Gⱼ are absolutely continuous on bounded intervals. Where all their derivatives exist we have, for every n,

```math
 \sum_{j=1}^{n}|G_j'(t)|\le L.
```

This follows by taking limits of the finite sums of absolute difference quotients. The derivative of a real Lipschitz function vanishes almost everywhere on each level set. Each coordinate on K takes at most two values, so the measurable function

```math
 b(t)=\sum_{j\ge1}|G_j'(t)|
```

is bounded by L almost everywhere and vanishes almost everywhere on K. Set it equal to zero on the null set where derivatives are missing. Absolute continuity in each coordinate and Tonelli's theorem give

```math
 \|G(v)-G(u)\|_1\le\int_u^v b(t)\,dt\qquad (u<v).
```

For each positive η choose a bounded open neighborhood of K on which the integral of b is less than η. Its component intervals cover K, and their images have total diameter less than η by the preceding inequality. Thus the one-dimensional Hausdorff measure of g(D) is zero. □

A countable union of purely 1-unrectifiable subspaces has the same property, by restricting a given Lipschitz map to the inverse image of each subspace. Apply the lemma to the portions in Lemma 2 and add the singleton {o}.

# 4. Every flat map is constant

**Proof of Theorem 1.** Fix a starting set A with h(A) < 1 and a number ε > 0. We build an increasing sequence of sets beginning with A₀ = A. Call an index j admissible at B if it is outside B and

```math
 \frac1j<s(B),\qquad
 d_Y(f(x_{B\cup\{j\}}),f(x_B))\le\frac{\varepsilon}{j}.
 \tag{4}
```

At any B under consideration, all sufficiently large unused indices are admissible. In fact, (3) bounds the step by 3/j, and (1) bounds the ratio of image distance to step length by ε/3 for all sufficiently small steps from the fixed point x_B. There are arbitrarily large unused indices since the harmonic series diverges.

At stage n choose the **least** admissible index jₙ and put Aₙ₊₁ = Aₙ ∪ {jₙ}. Let B be the union of the Aₙ. Monotone convergence gives h(B) ≤ 1. We claim that equality holds.

Suppose instead that h(B) < 1. Then the binary vectors u of the successive sets converge in ℓ₁ to u_B, so the corresponding points converge to x_B by (3). By (1) at x_B, choose a fixed index j outside B so large that 1/j < s(B) and

```math
 d_Y(f(x_{B\cup\{j\}}),f(x_B))<\frac{\varepsilon}{2j}.
```

The points obtained by adjoining that same j to Aₙ converge to the point obtained by adjoining it to B. Continuity and the strict slack in the last bound imply that j is admissible at every sufficiently late stage. Consequently jₙ ≤ j for all sufficiently large n. The jₙ are distinct, a contradiction. This is where the least-index rule matters. It avoids any uniformity assumption on the radii in (1).

We have proved h(Aₙ) → 1, hence the points tend to o by (3). It follows from continuity at o and (4) that

```math
 d_Y(f(x_A),f(o))
 \le\varepsilon\sum_{n\ge0}\frac1{j_n}
 =\varepsilon(1-h(A)).
```

The starting point is fixed while ε is arbitrary. Thus f is constant. A nontrivial clopen subset would have a continuous nonconstant indicator function which is locally constant, contradicting the result. This also proves connectedness. □

**Corollary 4.** There is a complete separable bounded metric space M whose Lipschitz-free space has the Schur and Radon–Nikodým properties, yet the subspace of locally flat functions in its pointed Lipschitz dual is zero.

**Proof.** For complete purely 1-unrectifiable spaces the two Banach space properties follow from [1]. Theorem 1 gives the last assertion, since a constant vanishing at the basepoint is zero. □

# References

1. R. J. Aliaga, C. Gartland, C. Petitjean and A. Procházka, [Purely 1-unrectifiable metric spaces and locally flat Lipschitz functions](https://doi.org/10.1090/tran/8591), Transactions of the American Mathematical Society 375 (2022), 3529–3567.

2. R. J. Aliaga, [Lipschitz-free spaces and purely 1-unrectifiable metric spaces](https://arxiv.org/abs/2606.02918), 2026. The separation problem is recorded as Question 2.7 in [the source catalogue](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/functional-analysis-operator-theory-part-1.md#q1743).

Wentao Li initiated the investigation. Codex (OpenAI) developed the construction and proof and wrote the manuscript.
