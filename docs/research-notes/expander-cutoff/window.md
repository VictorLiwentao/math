# A two-thirds window from commuting surprise matrices

Wentao Li and ChatGPT (OpenAI) · December 25, 2026 · Research draft

We consider the vertex-transitive expander cutoff conjecture, [Salez, Problem 2.3](https://arxiv.org/abs/2508.21055). This note handles a symmetry condition and gives a quantitative version of a conditional drift argument. It leaves open the general problem.

Let $G$ be a finite connected vertex-transitive graph of degree at most $D$. Let $P$ be its simple random walk kernel, $Q_t=\exp(t(P-I))$ for $t\ge0$, $N=|V(G)|$, and $F_m(x,y)=-\log Q_m(x,y)$ for positive integers $m$. Products below are ordinary matrix products, and the logarithm defining $F_m$ is entrywise.

**Theorem.** Suppose $Q_1F_m=F_mQ_1$ for every positive integer $m$. For the stationary rate-one continuous-time walk,
$$
\operatorname{Var}(F_t(X_0,X_t))\le C_D t^{4/3}\quad (t=1,2,\ldots).
$$
For a family satisfying the same commutation hypothesis with the spectral gap of $I-P$ bounded below by $\gamma>0$, and $N$ tending to infinity, this gives total variation cutoff with
$$
t_{\rm mix}(\varepsilon)-t_{\rm mix}(1-\varepsilon)
\le C_{D,\gamma,\varepsilon}(\log N)^{2/3}\quad(0<\varepsilon<1/2).
$$
The commutation hypothesis holds if the algebra of matrices invariant under the automorphism group is commutative, or if every pair of vertices can be interchanged by an automorphism. In the latter case $Q_1F_m$ is invariant, hence symmetric, and its transpose is $F_mQ_1$.

## Nested differences

Write $H(i,j)=F_{j-i}(X_i,X_j)$ for integer times $i<j$, and put $H(i,i)=0$. Changing either endpoint by a single unit changes $H$ by at most $C_D$ in $L^2$. For instance
$$
A=H(i,j)-H(i+1,j)\le -\log Q_1(X_i,X_{i+1}).
$$
The right side has bounded second moment. Indeed on a particular path of $k$ jumps it is at most $1+\log(k!)+k\log D$, and $k$ has Poisson law of mean one. For the other tail, $\mathbb E e^{-A}\le1$ by cancelling $Q_{j-i-1}$ in the three-time path probability and summing, with equality for $j-i>1$. Reversibility gives the other endpoint estimate.

Define
$$
Z(i,j)=H(i,j-1)-H(i+1,j),\qquad j-i\ge2.
$$
Its $L^2$ norm is at most $2C_D$ by inserting $H(i+1,j-1)$. Conditioning on the path from $i+1$ to $j-1$ with respective endpoints $x,y$, reversibility and the Markov property give
$$
\mathbb E[Z(i,j)\mid X_{[i+1,j-1]}]=(Q_1 F_{j-i-1}-F_{j-i-1}Q_1)(x,y)=0.
$$
In particular $Z(i,j)$ and $Z(i',j')$ are orthogonal whenever $i<i'<j'<j$.

Fix $t\ge1$ and $1\le w\le t$. Form the sum
$$
S=\sum_{m=t}^{t+w-1}\sum_{i=0}^{t-1}Z(i,i+m+1)
  =\sum_{m=t}^{t+w-1}\big(H(0,m)-H(t,t+m)\big).
$$
Group the summands on the left by $2i+m+1$. Members of each group have the same midpoint, hence distinct members are strictly nested. Their squared $L^2$ norms therefore add. There are at most $4t$ groups and $tw$ terms in total. Cauchy–Schwarz gives $\|S\|_2\le4C_D t\sqrt w$. The unit endpoint estimate gives
$$
\|H(0,t)-H(t,2t)\|_2\le 4C_D t/\sqrt w+2C_D w .
$$
By transitivity and the Markov property, the two terms on the left are independent and identically distributed. Their squared difference has expectation twice the desired variance. Choose $w=\lceil t^{2/3}\rceil$.

## Total variation

Write $t=\lceil t_{\rm mix}(1-\varepsilon)\rceil$. For all sufficiently large $N$, bounded degree implies $t\gtrsim_{D,\varepsilon}\log N$ by considering a ball containing at least $1-\varepsilon/2$ of the walk's probability. The spectral bound gives $t\le C_{\gamma,\varepsilon}\log N$ by the $L^2$ estimate. Let $W=H(0,t)$ and let $\sigma$ denote its standard deviation. For $a=\log(2/\varepsilon)$ the set of endpoints with $W<\log N-a$ at a fixed start has uniform mass at most $e^{-a}$. Thus $\mathbb P(W\ge\log N-a)\ge\varepsilon/2$. Chebyshev implies $\mathbb EW\ge\log N-a-2\sigma/\sqrt\varepsilon$. A further application gives
$$
\mathbb P(W<\log N-L)\le\varepsilon/4,\qquad L=a+4\sigma/\sqrt\varepsilon .
$$
Retain only the part of the probability row whose entries are at most $e^L/N$. This subprobability density relative to uniform is bounded by $e^L$ with mean at most one. Its $L^2$ deviation from its mean is at most $e^{L/2}$, hence after $s=(L/2+\log(2/\varepsilon))/\gamma$ further time its total variation deviation from its mass times uniform is at most $\varepsilon/4$. The discarded mass adds at most $\varepsilon/4$. Since $L=O_{D,\varepsilon}(t^{2/3})$, this proves the assertion. Compare [Salez's varentropy criterion](https://arxiv.org/abs/2307.10066).

## The remaining term

For general transitive graphs let
$$
b_m^2=\frac1N\sum_{x,y}Q_{m-1}(x,y)
  |(Q_1F_m-F_mQ_1)(x,y)|^2.
$$
Subtracting each conditional mean before using orthogonality, and estimating the rest by the triangle inequality, gives
$$
\sqrt{2\operatorname{Var}(H(0,t))}
\le 4C_D t/\sqrt w+2C_D w+\frac tw\sum_{m=t}^{t+w-1} b_m .
$$
Thus average decay of $b_m$ on suitable windows suffices. This estimate does not show that decay for general vertex-transitive expanders.

## Approximate reversals

Here is another consequence that does not require exact symmetry of any pair. For $n=\log N$, set
$$
r_N=1+\max_{x,y}\min_{\phi\in\operatorname{Aut}(G),\,\phi x=y}
d(\phi y,x)
$$
with graph distance $d$. Under the expander and bounded degree assumptions, $r_N=o(n)$ implies cutoff with a window $O_{D,\gamma,\varepsilon}(n^{3/4}r_N^{1/4})$.

Indeed $F_m$ is uniformly Lipschitz in each variable when $m\asymp n$. To see this, the spectral bound at time $C n$ for a sufficiently large $C$ gives $Q_{Cn}(x,y)\ge1/(2N)$ for all pairs. Poisson tails imply diameter $O(n)$, since more than $C'n$ jumps have probability less than $1/(2N)$ for large $C'$. A prescribed shortest path then yields $Q_m(x,y)\ge e^{-C''n}$. If $y,z$ are neighbors, append a step from $y$ to $z$ to every path terminating at $y$ with at most $An$ jumps. The resulting paths contribute at least the fraction $m/(D(An+1))$ of the original mass to $Q_m(x,z)$. A sufficiently large $A$ makes the discarded tail at most half the original mass uniformly. Interchanging $y,z$ proves the Lipschitz assertion. By invariance, $(Q_kF_m)(x,y)=(Q_kF_m)(y,\phi y)$ whenever $\phi x=y$. The second variable is uniformly Lipschitz by averaging. Comparing with $(Q_kF_m)(y,x)=(F_m Q_k)(x,y)$ gives $|(Q_k F_m-F_m Q_k)(x,y)|\le C r_N$ uniformly for such $m$ and all $k$.

Now observe the stationary walk every $k$ units of time and replace $F_m$ by $F_{km}$ throughout the nested-difference proof. A unit change on the new time scale costs $O(k)$ in squared-mean norm by telescoping. Put $T=\lceil t/k\rceil$ for the integer $t$ used in the total variation proof. Subtract each conditional mean as in the preceding paragraph to get
$$
\sqrt{\operatorname{Var}(H(0,kT))}
\le C\big(kT/\sqrt W+kW+T r_N\big)
$$
for any $1\le W\le T$. The distance from $kT$ to $t$ is at most $k$. Taking $k=\lceil n^{1/4}r_N^{3/4}\rceil$ and $W=\lceil T^{2/3}\rceil$ gives the stated window by the same argument.
