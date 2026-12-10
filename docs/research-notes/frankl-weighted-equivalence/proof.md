# Increasing weights and certificate support in union-closed families

Wentao Li and GPT-6.2 Astra (OpenAI) · December 10, 2026

Frankl's conjecture asserts that every finite union-closed family containing a nonempty member has an element in at least half its members. The following arguments give an equivalent linear inequality and a universal obstruction to proving it with a bounded number of coordinates. They do not prove or refute the conjecture. We make no priority claim for the reformulation or the obstruction.

## The 2016 question and earlier results

In January 2016 Tim Gowers asked whether ordinary Frankl implies the version with arbitrary positive weights increasing on a union-closed family. The constant-weight converse is immediate. Tobias Fritz later reported an implication for weights that are powers of two assuming Poonen's stronger conjecture. The Polymath lattice notes already implement those weights with Boolean fibres. [Archived proof sketch](https://web.archive.org/web/20191023112850id_/http://michaelnielsen.org/polymath1/index.php?title=Lattice_approach#From_strong_FUNC_to_weighted_FUNC) The tensor construction in Proposition 1 uses ordinary Frankl alone and handles arbitrary positive increasing weights. It answers the equivalence question as posed. A search of the sources identified here found no previous proof of the unrestricted implication. Publication priority remains unestablished. [Gowers's question](https://gowers.wordpress.com/2016/01/21/frankls-union-closed-conjecture-a-possible-polymath-project/#comment-153641) · [Fritz's partial result](https://gowers.wordpress.com/2016/02/22/func4-further-variants/#comment-155439)

Fritz gave the decomposition into upper-set indicators. Alec Edgington gave the five-cycle obstruction and the exact three-in-seven count used below. The ground-element weights and test-family inequalities have antecedents in Poonen's criterion and in Pulaj and Wood's restricted tests (Theorem 5.1). None of those cited results states the growing support lower bound proved here. [Fritz](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154704) · [Edgington](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154685) · [Poonen (1992)](https://doi.org/10.1016/0097-3165(92)90068-6) · [Pulaj and Wood](https://arxiv.org/abs/2301.01331)

## Increasing measures

Let $F$ be such a family, with ground set $V=\bigcup F$. A positive weight $w:F\to(0,\infty)$ is increasing in the weak sense of $A\subseteq B\Rightarrow w(A)\le w(B)$. Normalize $w$ into a probability distribution $P$ by dividing by $\sum_A w(A)$.

**Proposition 1.** Frankl's conjecture is equivalent to the assertion that every such $F,w$ has a coordinate $v$ with $P(v\in A)\ge 1/2$.

**Proof.** The weighted assertion includes $w\equiv1$. For the other implication, suppose $\max_vP(v\in A)=1/2-\delta$ with $\delta>0$. Rescale $w$ so that $\min w=1$. For each tuple $a=(A_1,\ldots,A_m)\in F^m$ put

$$L(a)=\left\lfloor\sum_{j=1}^m\log_2 w(A_j)\right\rfloor.$$

Realize the tuple on $m$ disjoint copies of $V$. Adjoin to it any subset of the first $L(a)$ coordinates of a fresh label set of size $\max L$. The resulting family is union-closed because each $A_j\cup B_j$ belongs to $F$ and $L(a\cup b)\ge\max(L(a),L(b))$. Distinct tuples give disjoint label fibres. Every fresh coordinate is present in exactly half the members of each fibre in which it is allowed and is absent from at least one fibre with $L(a)=0$. Thus its total frequency is strictly below half.

Let $Q$ be the law of the unlabelled tuple under a uniform choice from this new family. Relative to $P^{\otimes m}$ its density is $R/\mathbb E R$, where $R(a)=2^{L(a)}/\prod_j w(A_j)\in(1/2,1]$. For fixed $v$, put $Z=m^{-1}\sum_j1_{v\in A_j}$. Exchangeability identifies the $Q$-frequency of each copy of $v$ with $\mathbb E_Q Z$. Under the product law, $\operatorname{sd}(Z)\le1/(2\sqrt m)$ and $\operatorname{sd}(R)\le1/4$. Cauchy–Schwarz gives

$$\left|\mathbb E_Q Z-P(v\in A)\right|=\frac{|\operatorname{Cov}(Z,R)|}{\mathbb E R}\le \frac{1}{4\sqrt m}.$$

Choose $1/(4\sqrt m)<\delta$. The unweighted enlarged family then contradicts Frankl's conjecture. $\square$

## A simultaneous certificate for all upsets

An upset $U\subseteq F$ contains every $B\in F$ above any of its members in the inclusion order. Define $M_{vU}=|\{A\in U:v\in A\}|/|U|$ for nonempty upsets.

**Proposition 2.** Frankl's conjecture is equivalent to the assertion that every $F$ admits a probability distribution $\lambda$ on $V$ satisfying

$$\sum_v\lambda(v)M_{vU}\ge\tfrac12\quad\text{for every nonempty upset }U\subseteq F.\tag{1}$$

**Proof.** A nonnegative increasing mass function decomposes by its finite level sets into a nonnegative combination of indicators of upsets. Upon normalization it is a mixture of the uniform laws on those upsets. Conversely, every such mixture has increasing masses. Proposition 1 permits zero masses by mixing with an arbitrarily small amount of the uniform law on $F$ and passing to the limit. Consequently, that proposition says exactly that $\min_{\rho}\max_v\sum_U M_{vU}\rho(U)\ge1/2$, where $\rho$ is a probability distribution on upsets. Finite minimax makes this equal to $\max_{\lambda}\min_U\sum_v\lambda(v)M_{vU}$, yielding (1). Directly, (1) applied to $U=F$ implies the original conjecture. $\square$

A certificate with all its mass on $v$ would inject each member missing $v$ into a distinct superset containing $v$. Indeed, the upset generated by any collection $D$ of missing members contains all their possible images, and the upset inequality gives at least $|D|$ images. Hall's theorem supplies the injection. Conversely, such an injection restricts to every upset. Edgington showed that this route fails for the family formed by the unions of edges of the five-cycle with vertices numbered modulo 5. Its 17 members are the empty set, five consecutive intervals of each size 2, 3, and 4, and the full cycle. In the principal upset of the edge $\{2,3\}$, just three of seven members contain 0. Rotation rules out every point mass. The uniform distribution certifies all upsets. Match each edge to its clockwise extension of length three and match the empty set to the full cycle. Each negative contribution to $2|A|-5$ then has a distinct superseding positive contribution.

There is a polynomial-size linear program for the whole condition on any explicitly listed $F$. For a fixed $\lambda$ set $b(A)=2\sum_{v\in A}\lambda(v)-1$. Orient the inclusion-cover graph upward. Then (1) is equivalent to nonnegative flows $f$ on the cover edges and nonnegative remainders $q(A)$ satisfying

$$b(A)=q(A)+\sum_{B\lessdot A}f(B,A)-\sum_{A\lessdot B}f(A,B).$$

Summing over an upset proves necessity of its inequality. Conversely, route $-b(A)$ units from each negative vertex upward to positive vertices of capacity $b(B)$. In the source/sink network with unbounded capacities on the cover edges, a finite cut has an upset on its source side inside the poset. Its capacity meets the total source supply precisely when the sum of $b$ on that upset is nonnegative. Max-flow/min-cut supplies the required flows and the unused positive capacities give $q$. Allowing $\lambda$ to vary leaves all constraints linear. The obstacle to a universal proof is feasibility for an arbitrary family.

## A simultaneous unconditional bound

**Proposition 3.** Every finite union-closed family containing a nonempty set admits a distribution $\lambda$ on its ground set for which every nonempty upset has $\lambda$-weighted frequency at least $0.3828852549667978$.

**Proof.** Let $P$ have increasing mass on $F$, and let $X,Y$ be any coupling of two samples with law $P$. With $Z=X\cup Y$, the mass $P(Z)$ is at least $P(X)>0$ almost surely. The relative entropy inequality and monotonicity therefore give

$$H(Z)\le -\mathbb E\log P(Z)\le -\mathbb E\log P(X)=H(X).\tag{2}$$

The one-coordinate estimates in Costa and Sadhu, Proposition 6.3 and the proof of Theorem 1.2, hold for every distribution on a bit's conditional probability. Specifically, if all ground-coordinate frequencies are at most $c<0.3828852549667978$, their two sequential coupling protocols satisfy a weighted lower bound of $\gamma H(X)$ for the union entropies, with $\gamma=(1-c)/(1-0.3828852549667978)>1$. To see why this applies to a nonuniform law, at coordinate $i$ take $s,t$ to be the two conditional probabilities of a 1 given each sample's own preceding bits. Both samples have marginal $P$, so $s,t$ have the same law $\mu_i$ and $\int s\,d\mu_i=P(i\in X)$. Conditioning on both prefixes lower bounds $H(Z_i\mid Z_{<i})$ by the expected binary entropy of that protocol's union bit given the prefixes. The cited estimate, averaged over the two protocols, bounds this term below by $\gamma\int h(s)\,d\mu_i$. Sum over $i$ and use the entropy chain rule. This contradicts (2) if $H(X)>0$. A point mass with increasing weights is on the unique maximal member $V$ and has every ground coordinate present. Minimax as in Proposition 2 now proves the claim. $\square$

**Transfer of a subsequent certificate.** A December 2026 preprint of Astronage reports a stronger bound, $0.3850905$, through a finite certificate using union entropies, conditional union entropies after a common prefix, and ordered insertions into a projected trace. The same certificate gives a simultaneous weighted-upset bound strictly above $0.3850905$ for each fixed family, conditional on the reported certificate inequalities. The mathematical changes of hypothesis are as follows.

First, (2) holds more generally for any random $Z\in F$ with $Z\supseteq X$ pointwise, by the same relative entropy argument. Fixing a trace in a common prefix gives a union-closed fibre, and the conditional masses there are still increasing. Thus (2) supplies the global and suffix entropy budgets in Section 2 of the preprint, with $H(X)$ in place of $\log|F|$.

For the extra projection budget, write $T$ for a coordinate trace of $X$. The ordered insertion proof changes it to a trace $T'\supseteq T$ in the projected support. Choose one representative $Y(t')\in F$ for every trace $t'$ and set $X'=X\cup Y(T')$. Its trace is exactly $T'$. Then $H(T')\le H(X')\le H(X)$. In the proof of Astronage's Lemma 3.1 the lower bound on $H(T')-H(T)$ comes from the forward insertion entropy and a reverse cross-entropy bound, both valid for any law of $T$. The new upper bound gives that lower bound directly against $H(X)-H(T)$, which is the budget required in equation (5). The entropy partition in equation (2) of the preprint now sums to $H(X)$. The remaining posterior, marginal, coupling, and integer-certificate comparisons in its Lemma 5.1 then give the same contradiction for $H(X)>0$. Its zero-entropy case again has $X=V$ almost surely. Minimax and compactness, allowing increasing masses equal to zero, give the strict bound for the simultaneous certificate of each fixed $F$. This transfer uses the preprint's certificate as input. We have not rerun its Lean verification or formalized the weighted extension.

The usual frequency bound is the special case where the upset is the entire family. The present statement uses the same distribution $\lambda$ for all its upsets.

## No universal bound on the support

**Theorem.** For every $r\ge1$ there is a finite union-closed family $F_r$ satisfying (1) for the uniform distribution on its ground set, whereas for each set $S$ of at most $r$ ground elements some principal upset gives every member of $S$ frequency strictly below $1/2$. Hence every simultaneous certificate for $F_r$ has support larger than $r$.

**Proof.** Take $d=2r+1$ and $k=4r+2$. Put $V=[k]^d$ with Hamming distance. An axis line varies a single coordinate and has $k$ points. Write $H$ for the family of all unions of axis lines, including the empty union, and put

$$F_r=\{\varnothing\}\cup\{B\in H:|B|\ge |V|/2\}.$$

This is union-closed. Every nonempty member has at least half the points, so the uniform law on the ground set verifies (1) in every upset that excludes $\varnothing$. An upset that includes $\varnothing$ contains $V$, whose surplus cancels the empty set's deficit.

Fix $1\le s=|S|\le r$. Write $N$ for the union of the closed radius-one balls about $S$, $A=V\setminus N$, and $D=N\setminus S$. For $x\ne z$, at most two axes through $x$ contain a point in the radius-one ball of $z$ other than $x$. When the distance is one, only the differing axis qualifies. When it is two, only the two differing axes qualify. Greater distances give none. Thus every $x\notin S$ has a line through it whose other points avoid $N$, since $d>2s$. For $x\in A$ this line stays in $A$, so $A$ is a union of lines. For $x\in D$ it gives $A\cup\{x\}\in H$. Moreover,

$$2|N|\le 2r[1+d(k-1)]\le 2rdk\le k^3\le k^d.$$

Thus $A\in F_r$, and every $A\cup R$ with $R\subseteq D$ belongs to $F_r$. Each such member lies in the principal upset $U=\{B\in F_r:A\subseteq B\}$, giving $|U|\ge2^{|D|}$.

To contain a given $i\in S$, a union of lines must include one of the $d$ full lines through $i$. All their points lie in $N$, and each such line includes at least $k-s$ satellite points of $D$. Specifying one such line leaves at most $2^{|D|-(k-s)}$ choices of satellite set and $2^{s-1}$ choices of other targets. Consequently

$$M_{iU}\le d\,2^{2s-k-1}\le (2r+1)2^{-2r-3}<\tfrac12.$$

The same upset works for every $i\in S$. This completes the proof. $\square$

Taking any larger $k$ drives all the designated frequencies arbitrarily close to zero together. The witnesses $U$ depend on $S$. The existence of a common distribution for *all* union-closed families remains the exact missing part of this approach.

### A polynomial-size construction

The same obstruction can be achieved on $n=q^4$ points with $q$ the smallest power of two at least $4r+2$. In particular $q<8r+4$. Use the ground set $V=\mathbb F_q^4$ and all affine lines of the $q$ directions

$$v_t=(1,t,t^2,t^3),\qquad t\in\mathbb F_q.$$

Any four distinct direction vectors are linearly independent by the Vandermonde determinant, as are all smaller selections. Let $N(s)$ be the union of the lines through $s$ in those directions. For $x\ne s$, a line through $x$ in direction $t$ that meets $N(s)$ away from $x$ gives $x-s=av_t+bv_u$ for some $u$, with $a\ne0$. If $x-s$ is parallel to a selected direction, the only possible direction $t$ is that same one, by independence. Otherwise $a,b$ must both be nonzero and $t\ne u$. Two distinct unordered pairs representing $x-s$ would give a nontrivial dependence on at most four chosen directions. Thus at most two directions through $x$ can meet $N(s)$ away from $x$.

Take $N=\bigcup_{s\in S}N(s)$. There are $q>2r$ directions, so all the earlier conclusions about the pinned core $A$ and its satellites follow. We have $|N|\le r(1+q(q-1))<q^4/2$. With line size and degree both $q$, each target's frequency in the principal upset is at most $q\,2^{2r-q-1}<1/2$. The inequality follows because $q2^{-q}$ decreases for integers $q\ge2$ and $(4r+2)2^{-2r-3}<1/2$ for $r\ge1$. The dense truncation again provides a uniform certificate. As $q<8r+4$, the minimum support required in these examples is $\Omega(n^{1/4})$. Selecting $r=\lfloor(q-2)/4\rfloor$ along powers of two gives the same conclusion directly. Along this sequence $q\,2^{2r-q-1}$ tends to zero, so the same asymptotic support obstruction holds at every fixed positive frequency threshold, including that of Proposition 3.

## Exact finite checks

The accompanying `verify.py` checks all 4,958 union-closed families on four labelled points with at least one nonempty member. Each has at least one coordinate with the upward injection above. Thus five points is the smallest ground size on which every such injection can fail. The script also enumerates every nonempty upset of the five-cycle family and checks the uniform certificate on all 245. It also computes the principal-upset frequencies for every isomorphism class of target pairs on $[7]^5$. These smaller parameters still satisfy $d>2r$, $2|N|\le|V|$, and $d\,2^{2r-k-1}=5/16<1/2$ for $r=2$. Pairs fall into five classes by Hamming distance. The checker inspects all $7^5$ points to check the required geometry in each class. It then counts possible satellite subsets exactly by Boolean Möbius inversion over the at most ten lines incident to the targets. The frequencies of either target are

| Distance | Frequency |
|---|---|
| 1 | $48529121/585400033$ |
| 2 | $23601950881074689/333657547213229569$ |
| 3, 4, 5 | $81305281/1155047105$ |

## Primary sources checked

- Justin Gilmer proved the first dimension-independent constant via the entropy of the union of two independent samples. [A constant lower bound for the union-closed sets conjecture](https://arxiv.org/abs/2211.09055)
- Masoud Zargar investigated product-form weights on the ground elements. Proposition 1 above concerns arbitrary weights increasing on the poset of member sets. [The union-closed sets conjecture for non-uniform distributions](https://arxiv.org/abs/2305.19338)
- Christopher Bouchard states the classical conjecture and its lattice formulation and derives necessary conditions for minimum counterexamples. [On the lattice formulation of the union-closed sets conjecture](https://arxiv.org/abs/2503.00277)
- Simone Costa and Ankan Sadhu report $c_{\mathrm{UC}}\ge0.3828852549667978$ and an upper limit of $0.3828852599667\ldots$ for the inequality used in that work. The latter limit applies to their method. [Beyond Liu's 0.382709 threshold for the union-closed sets conjecture](https://arxiv.org/abs/2610.02295)
- Asaka Astronage reports a uniform bound strictly above $0.3850905$ and a Lean 4 proof of the family-wise statement. Sections 2, 3.1, and 5 supply the budgets and numerical inequality used in the weighted transfer. [A strict 38.50905% frequency bound for union-closed families](https://hexagonmath.org/2612.00374)

T. Gowers and contributors discussed several distinct weighted variants and union-preserving injections in the Polymath project. [FUNC1: strengthenings, variants, potential counterexamples](https://gowers.wordpress.com/2016/01/29/func1-strengthenings-variants-potential-counterexamples/)
