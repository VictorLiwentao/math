# A real Banach space with zero Lipschitz numerical index and positive linear numerical index

**Wentao Li and Codex (OpenAI) · 28 December 2026**

We construct a real Banach space X with Lipschitz numerical index zero and classical numerical index at least 1/20. This answers the question of Wang, Huang and Tan in the negative. We use an almost disjoint family to realize a quotient onto an uncountable coordinate space. The quotient has a Lipschitz right inverse, whereas every bounded linear map back into the original space annihilates all but countably many coordinate vectors. A norm testing pairs of coordinates converts this distinction into a uniform obstruction to linear rotations.

# 1. The two indices

For a real Banach space X and a Lipschitz map F from X to itself with F(0) = 0, put

```math
 v_L(F)=
 \sup_{\substack{x\ne y,\ x^*\in X^*\\
                  \|x^*\|=1,\ x^*(x-y)=\|x-y\|}}
 \frac{|x^*(F(x)-F(y))|}{\|x-y\|}.
```

The Lipschitz numerical index is the infimum of this radius over maps of Lipschitz constant one. For a bounded linear operator T the radius reduces to the classical numerical radius

```math
 v(T)=\sup_{\|x\|=\|x^*\|=x^*(x)=1}|x^*(Tx)|.
```

The classical index n(X) is the infimum of v(T) over operators of norm one. Thus the Lipschitz index is at most the classical index. Wang, Huang and Tan [1] asked whether the two indices coincide. Pérez-Hernández [2] proves equality for separable real spaces and real dual spaces.

**Theorem 1.** There exists a real Banach space X for which

```math
 \boxed{\displaystyle n_L(X)=0,\qquad n(X)\ge\frac1{20}.}
```

The nonlinear maps will rotate a family of real two-dimensional quotient coordinates. Throughout, complex numbers stand for vectors in a Euclidean plane. All operators, spaces and norming functionals are real.

The construction needs two features at once. A Lipschitz map must rotate every quotient coordinate without a large contribution to its numerical radius from the rest of the norm. A linear operator should be unable to rotate even a single coordinate cheaply. Taking a supremum of separate Euclidean norms would allow the latter operation. Instead we test both the sum and the difference of any two plane coordinates. A linear operator with small numerical radius is then close to a rotation on each such test. The second coordinate in a pair can always be chosen to rule out that rotation.

# 2. A quotient with a Lipschitz section

We recall the almost disjoint construction underlying the example of Aharoni and Lindenstrauss [3]. Write Γ for the uncountable set of infinite binary sequences, and enumerate the finite binary strings by the positive integers. For γ in Γ let Aγ be the infinite set of indices of its finite prefixes. Distinct such sets have finite intersection. Define

```math
 Z=\overline{\operatorname{span}}
     \left(c_0(\mathbb N)\cup\{\mathbf1_{A_\gamma}:\gamma\in\Gamma\}\right)
          \subseteq\ell_\infty(\mathbb N),
 \qquad E=c_0(\Gamma).
```

Here E consists of the real families for which every positive threshold is exceeded in absolute value at only finitely many coordinates. Let eγ be the γth unit vector of E.

**Lemma 2.** There is a surjective linear contraction q from Z onto E and a map s from E to Z, vanishing at zero, such that

```math
 qs=I_E,\qquad \operatorname{Lip}(s)\le2.
```

On the other hand, for every bounded linear operator A from E to Z, the set of γ for which Aeγ is nonzero is countable.

**Proof.** Define

```math
 (qz)_\gamma=\lim_{\substack{n\to\infty\\n\in A_\gamma}}z(n).
```

On the indicated algebraic span these limits exist and have finite support, since the intersections are finite. The resulting map has norm at most one and extends by continuity, with the same limit formula. For y in E put

```math
 s(y)(n)=
 \sup\big(\{0\}\cup\{y_\gamma:n\in A_\gamma\}\big)
 -
 \sup\big(\{0\}\cup\{-y_\gamma:n\in A_\gamma\}\big).
```

Each supremum is 1-Lipschitz in y. If y is finitely supported, s(y) differs from the sum of yγ times the corresponding indicators at only finitely many indices. Thus s(y) belongs to Z and qs(y) = y. Approximation by finitely supported vectors proves this for every y.

Finally, for each integer n the functional taking y to (Ay)(n) belongs to the dual of E, so it has at most countable support. Indeed, the sum of the absolute values of its coefficients on any finite set is bounded by its norm, by testing signs. A countable union over n proves the last assertion. □

# 3. The norm and the Lipschitz rotations

For each integer R ≥ 2 put a norm on the real product Z × E. Write u = (z,y) and introduce the plane coordinates and the pair tests

```math
 \begin{aligned}
 g_\gamma(u)&=R(qz)_\gamma+i y_\gamma,\\
 L_{\alpha\beta}^{\sigma}(u)
    &=g_\alpha(u)+\sigma g_\beta(u)
       \quad(\alpha\ne\beta,\ \sigma\in\{1,-1\}).
 \end{aligned}
```

Equip the block indexed by R with the norm

```math
 \|u\|_R=\max\left\{\|z\|_\infty,\
                 \sup_{\alpha\ne\beta,\ \sigma=\pm1}
                    |L_{\alpha\beta}^{\sigma}(u)|\right\}.
 \tag{1}
```

Each individual plane coordinate is the average of the two tests using any fixed partner. Hence both the norm of y and R times the norm of qz are bounded by (1). Conversely (1) is bounded by a constant depending on R times the product norm. This proves completeness. Denote this block by X(R).

Take the real Banach space

```math
 X=\left(\bigoplus_{R=2}^\infty X(R)\right)_{c_0}.
```

Its elements are sequences of block vectors with norms tending to zero, under the supremum norm. In formulas involving just one block we apply its coordinate maps to elements of X by first taking that block.

**Lemma 3.** For every R ≥ 2 there is a Lipschitz map F(R) on X, vanishing at zero, such that

```math
 \operatorname{Lip}(F(R))=1,\qquad v_L(F(R))\le 2/R.
```

**Proof.** On the chosen block use the map

```math
 (z,y)\longmapsto \big(-s(y)/R,\ Rqz\big)
 \tag{2}
```

and set all other output blocks to zero. For u,v in X put h = u − v and k = F(R)(u) − F(R)(v). By Lemma 2 the Z component of k has norm at most 2‖h‖/R. The equality qs = I gives the exact relations, in this block,

```math
 g_\gamma(k)=i g_\gamma(h),\qquad
 L_{\alpha\beta}^{\sigma}(k)=i L_{\alpha\beta}^{\sigma}(h).
```

Thus the Lipschitz constant is at most one. Taking v = 0 and u supported on the chosen block with value (0,eγ) shows equality. For every real t, equation (1) gives

```math
 \|h+tk\|\le
 \max\{1+2|t|/R,\sqrt{1+t^2}\}\,\|h\|.
```

If a functional of norm one norms h, apply it to h + tk for both signs of t and let t tend to zero. Its absolute value on k is at most 2‖h‖/R. This proves the assertion for every norming functional, including those at ties in (1). □

# 4. Why a linear operator cannot do this

Fix a bounded real linear operator T on X and put ν = v(T). The next estimate concerns one block R and one pair test L in that block. It also controls the action of T from all other blocks.

**Lemma 4.** For each pair test L there is a real number a such that

```math
 |L(Tu)-iaL(u)|\le5\nu\|u\|\qquad(u\in X).
 \tag{3}
```

**Proof.** Write L for the test with indices α, β and sign σ. Define a real linear map J from the complex plane into X by using just block R, where its value at w is

```math
 Jw=\left(
  \frac{\operatorname{Re}w}{2R}
    \big(\mathbf1_{A_\alpha}+\sigma\mathbf1_{A_\beta}\big),
  \ \frac{\operatorname{Im}w}{2}(e_\alpha+\sigma e_\beta)
 \right).
```

We have LJw = w. The two nonzero candidate plane coordinates are w/2 and σw/2. For |w| = 1 the Z component has norm at most 1/R, even at intersections of the two sets. Every pair test other than L or its negative as a functional has modulus at most 1/2 on Jw. Indeed a test on the same pair with opposite relative sign gives zero, and all other pairs involve at most one of these coordinates. Thus J is isometric and we have the extra room

```math
 \left\|Jw\pm\tfrac12 h\right\|=1
 \quad\text{if } |w|=1,\quad Lh=0,\quad\|h\|\le1.
 \tag{4}
```

The real functional taking u to the real part of the product of the conjugate of w with L(u) has norm one and norms both vectors in (4). Subtracting the two resulting numerical-radius inequalities gives

```math
 |\operatorname{Re}(\overline w L(Th))|\le 2\nu.
```

Since w ranges over the unit circle, the restriction of LT to the kernel of L has norm at most 2ν.

Now set B = LTJ, a real linear map of the Euclidean plane into itself. Testing on Jw gives

```math
 |\operatorname{Re}(\overline w Bw)|\le\nu\quad (|w|=1).
```

Consequently the symmetric part of B has operator norm at most ν, and the skew-symmetric part is multiplication by ia for some real a. For any u, the vector u − JLu lies in the kernel of L and has norm at most 2‖u‖. We obtain

```math
 \begin{aligned}
 |L(Tu)-iaL(u)|
 &\le |LT(u-JLu)|+|(B-iaI)Lu|\\
 &\le 4\nu\|u\|+\nu\|u\|.
 \end{aligned}
```

This proves (3). □

**Proof of Theorem 1.** Lemma 3 gives the assertion for the Lipschitz index. To bound the linear index, fix a block R and consider the bounded linear map from E to Z obtained by inserting (0,y) into block R, applying T, and taking the Z component of the same block. By Lemma 2 there is a countable subset D of Γ outside of which this map annihilates every unit vector.

Fix any α and choose β outside D, distinct from α. Let b be the unit vector of X with value (0,eβ) on block R and zeros elsewhere. For either sign in the pair test L with indices α and β,

```math
 L(b)=\sigma i,\qquad \operatorname{Re}L(Tb)=0.
```

Taking real parts in (3) at b gives |a| ≤ 5ν. Applying (3) again, now at any u, yields

```math
 |L(Tu)|\le10\nu\|u\|.
```

Averaging the two tests bounds the α coordinate by the same quantity. This holds for every α, including those in D. Taking arbitrary pairs now gives

```math
 \sup_{\alpha\ne\beta,\ \sigma=\pm1}
 |L_{\alpha\beta}^\sigma(Tu)|\le20\nu\|u\|.
 \tag{5}
```

It remains to bound each ordinary integer coordinate of the Z component. For a unit ball vector u replace that coordinate by 1 and by −1 to obtain two vectors in the same unit ball. Indeed a change at one integer does not affect q. The corresponding coordinate functional, with the appropriate sign, norms each new vector. Hence the absolute value of that coordinate after applying T to either vector is at most ν. The original u is their convex combination, so the same bound holds for u.

Together with (5) this bounds the norm of block R of Tu by 20ν‖u‖. The block was arbitrary. Therefore ‖T‖ ≤ 20v(T), as claimed. □

The only use of uncountability in the linear estimate is the choice of β after T and α are fixed. It is essential that the choice can be made outside the countably many columns visible to the Z component. The Lipschitz section acts on every column. It is this difference that the pair tests detect.

# References

1. R. Wang, X. Huang and D. Tan, [On the numerical radius of Lipschitz operators in Banach spaces](https://doi.org/10.1016/j.jmaa.2013.08.054), Journal of Mathematical Analysis and Applications 411 (2014).

2. A. Pérez-Hernández, [Lipschitz vs Linear Numerical Index in Certain Banach Spaces](https://doi.org/10.1007/s00009-025-03044-5), Mediterranean Journal of Mathematics (2026). [Preprint](https://arxiv.org/abs/2507.18208).

3. I. Aharoni and J. Lindenstrauss, [Uniform equivalence between Banach spaces](https://doi.org/10.1090/S0002-9904-1978-14475-9), Bulletin of the American Mathematical Society 84 (1978), 281–283.

Wentao Li initiated the investigation. Codex (OpenAI) developed the counterexample and proof and wrote the manuscript.
