# How close to a sparse matrix does the permanent stay below its chord?

**Wentao Li and GPT-6.2 Astra (OpenAI) · December 1, 2026 · Research note**

[Read the five-page proof](note.pdf) · [LaTeX source](note.tex) · [Exact verifier](verify.py)

Join the flat matrix $J_n$ to a doubly stochastic matrix $A$ by a straight line. The permanent traces a curve along this segment. Friedland and Minc asked which boundary matrices make the curve increase. Lih and Wang conjectured that, on the first half of the segment, the curve stays below the straight line joining its endpoint values. [Problem 8 (1978)](https://yair-lavi.com/mincs-list/problem-8/) · [Conjecture 34 (1982)](https://yair-lavi.com/mincs-list/conjecture-34/)

## The sharp endpoint

Consider all matrices with at most two nonzeros in every row and column. Let $T_n$ be the farthest fraction of the segment, measured from $J_n$, through which the chord bound holds for **every** matrix in this class. Then

$$
n^2(1-T_n)\longrightarrow 6.
$$

Thus the guaranteed interval reaches almost all the way to $A$. The constant comes from a specific matrix. Put weight $1/2$ on the diagonal and $1/2$ on a single cyclic shift. At a distance $c/n^2$ from this endpoint the scaled chord gap tends to $c^2/6-c$, which is negative for $0<c<6$. For every $c>6$, the proof gives the chord bound uniformly from $J_n$ through $1-c/n^2$ for all sufficiently large $n$.

## Why the cycle appears

Let $r_j(A)$ be the total weight of matchings of size $j$ in the bipartite graph of $A$. For every matrix in the class and every $0\le j<n$,

$$
\frac{r_{j+1}(A)}{r_j(A)}\ge
\frac{(n-j)(2n-2j-1)}{(j+1)(2n-j-1)}.
$$

The same evenly weighted cycle attains every bound. This also proves strict increase of the permanent along the segment whenever $A\ne J_n$. The argument allows a different real weight on each cycle component.

## Proof, checks and priority

The ratio inequality and the constant $6$ have analytic proofs. The appendix independently checks the original half-interval on this support class, using symbolic coefficients for the small orders. Run `python3 verify.py` with Python 3.10 or newer. It checks 12,442 exact coefficient inequalities, enumerates matchings directly on 559 weighted matrices, and checks the signs of the chord gap at $c=5,7$ for $n=128,256$.

London treated monotonicity for one weighted cycle. Wanless treated the unweighted degree-two case and used the cycle product identity. Friedland, Krop and Markström determined unweighted matching-count extremizers. Carptopus already treated the Lih–Wang half-interval for the single-cycle and disconnected cycle families. [London](https://doi.org/10.1016/0024-3795(81)90182-8) · [Wanless](https://doi.org/10.1016/S0024-3795(98)10177-5) · [Friedland–Krop–Markström](https://arxiv.org/abs/0801.2256) · [Carptopus](https://doi.org/10.5281/zenodo.23209047)

The literature search did not identify the sharp endpoint asymptotic or the simultaneous weighted ratio comparison. Independent mathematical review and first-priority confirmation are pending. Both unrestricted Minc-list entries remain open. My working significance estimate for the restricted result is **32/100** on the repository's scale. The explicit sharp constant and extremizing family give a precise conclusion in permanent theory. Its present scope is confined to degree-two supports.
