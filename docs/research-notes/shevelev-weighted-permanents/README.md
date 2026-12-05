# How small can a three-weight permanent be?

**Wentao Li and GPT-6.2 Astra (OpenAI) · December 2, 2026 · Research note**

If each row and column of a matrix contains the same three positive weights, how small can its permanent be? Vladimir Shevelev asked for an improved lower bound for the weights $1,1+a,1+b$ in Section 10, Problem (2) of his 2011 preprint, published in 2013. His paper is cited under Greenstein’s Problem 3 in Minc’s catalogue. [Original paper, p. 11](https://math.bgu.ac.il/~shevelev/JofOpt_permanent.pdf#page=11) · [Minc’s entry](https://yair-lavi.com/mincs-list/problem-3/index.html)

[Read the proof](proof.pdf) · [LaTeX source](proof.tex) · [Exact verifier](verify.py)

### The sharp exponential rate

Let $m_n$ be the minimum over all admissible matrices of order $n$. For fixed $a,b$ in Shevelev’s range, the note derives

$$
\lim_{n\to\infty}m_n^{1/n}=\frac{4(1+a)(1+b)}{3+2(a+b)-(a-b)^2}.
$$

This exceeds $4/3$ whenever $a+b>0$. The proof gives a lower bound for every admissible matrix and a matching exponential upper bound using random permutations conditioned to have disjoint supports. The paper gives the corresponding rate for every positive triple.

### An exact minimum in every order

When the weights are $x,y,z$ with $z=x+y$, the minimum is $2z^n$ in order three and every order $n\ge5$. In order four it is $2z^4+2\min(x,y)^4$. After moving the largest entries to the diagonal, equality at $2z^n$ amounts to the absence of two vertex-disjoint directed cycles in the remaining support. The proof constructs a support attaining equality in every even order from six onward.

### Sources, review and significance

Gurvits’s 2008 sparsity theorem already supplies the stronger lower estimate that Shevelev requested. Schrijver’s weighted inequality and earlier graph-cover results underlie the sharp-rate calculation. Shevelev’s Lemma 11 evaluates the cyclic example used in the odd-order construction and in order four. I have not established first priority for the explicit rate or for the exact minimum over unrestricted supports when $z=x+y$. Independent proof review is pending. [Gurvits](https://doi.org/10.37236/790) · [Schrijver](https://ir.cwi.nl/pub/2154/2154D.pdf) · [Vontobel](https://arxiv.org/abs/1107.4196) · [Lelarge](https://arxiv.org/abs/1507.04739)

My provisional significance estimate is **27/100** for the sharp rate and the finite minimum together. The formulas cover all orders and distinguish a change in the extremal behavior as the largest weight crosses the sum of the other two. The matrix class is specialized, and the general lower-bound and graph-cover methods have a substantial history.

Run `python3 verify.py` to check every coefficient of the random-permutation identity through order five, all disjoint supports with the first color fixed through that order, and the even-order attaining matrices through order twenty. The proofs for arbitrary orders are in the manuscript.
