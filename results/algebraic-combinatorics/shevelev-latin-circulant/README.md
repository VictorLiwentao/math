# Counting Shevelev’s cyclic Latin rectangles

**Wentao Li and GPT-6.2 Astra (OpenAI) · December 1, 2026 · Algebraic combinatorics**

[Proof (PDF)](shevelev-latin-circulant.pdf) · [LaTeX](shevelev-latin-circulant.tex) · [Exact checks](verify.py)

Vladimir Shevelev asked for the number of three-row Latin rectangles in which column $i$ contains precisely the symbols $i,i+1,i+3$ modulo $n$. The rows and columns are labeled. This is Open Problem (4) in the closing section of his 2011 preprint, published in 2013. Lavi cites the paper under Greenstein’s Problem 3 on Minc’s list. [Original preprint](https://arxiv.org/abs/1104.4051) · [Journal paper, p. 11](https://math.bgu.ac.il/~shevelev/JofOpt_permanent.pdf#page=11) · [Minc’s list](https://yair-lavi.com/mincs-list/problem-3/index.html)

## Answer for every order

Set $s_0=3$, $s_1=0$, $s_2=2$ and $s_n=s_{n-2}+2s_{n-3}$. For every $n\ge4$, the answer is

$$
L_n=3s_n+9+3(-1)^n+6\cos(\pi n/2).
$$

For orders 4 through 10 this gives **24, 36, 48, 48, 120, 132, 192**. The proof follows four row labels across consecutive columns. Their multiplicities stay fixed, reducing the count to four small transition matrices. The PDF gives their complete cycle calculation. The verifier separately fills the Latin rectangles from their definition through order 14.

## The adjacent circulant conjecture

The manuscript also proves Section 10(3). If $M$ is any integer circulant of order $n$, $J$ is the all-ones matrix, and $m$ is any integer, then

$$
\operatorname{per} M\equiv(-1)^n\operatorname{per}(mJ-M)\pmod n.
$$

Marking an unused row in a partial matching shows that every nonconstant coefficient of $\operatorname{per}(M+tJ)$ is divisible by $n$. This works for all orders and for matrices with transitive row symmetry.

**Priority qualification.** The journal article describes composite orders as open. The 2011 preprint credits an earlier result for $m=1$ and arbitrary circulants. If that result allowed arbitrary integer entries, repeated unit shifts already give the congruence for every $m$. The 1988 paper’s coefficient domain has not been independently verified here. The catalogue score applies to the Latin-rectangle formula alone. [Shevelev’s preprint, final section](https://arxiv.org/pdf/1104.4051)

**Status and significance.** Complete written argument for the published counting question; first priority and independent proof review pending. A search under Latin rectangles, cyclic column sets and cubic bipartite edge colorings did not locate the formula. **26/100** reflects an exact answer for all sizes of a specific family, by an elementary transfer calculation. Greenstein’s general permanent-spectrum problem remains open.
