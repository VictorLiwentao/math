# When the largest triangle is forced in an optimal decomposition

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

For $T_t=\binom t2$, let $\mu(n)$ be the minimum of $\sum t_i$ over representations $n=\sum T_{t_i}$, and set $\mu(0)=0$. Hashuga, Herbine and Jensen used this function for the Apéry sets, genera and Frobenius numbers of quadratic numerical semigroups. Section 10 asks for tighter bounds. Reznick studied the inverse coverage problem for partitions with prescribed power sums. The cited works pose a direction rather than the eventual greedy statement below. Its independent priority is unconfirmed. [Hashuga, Herbine and Jensen](https://arxiv.org/abs/2009.01981) · [OEIS A336640](https://oeis.org/A336640) · [Reznick](https://doi.org/10.1016/0022-314X(89)90006-1)

## Eventual exact recurrence

For all sufficiently large $n$, every minimum-cost representation includes the largest triangle $T_t\le n$. Hence $\mu(n)=t+\mu(n-T_t)$. A constant table and $O(\log\log(n+3))$ integer square roots suffice to compute $\mu(n)$.

**Proof.** The largest index at weight $s$ is $\sqrt{2s}+O(1)$, leaving residual $O(\sqrt{s+1})$. Gauss's three-triangular-numbers theorem represents that residual with three indices, each $O((s+1)^{1/4})$. Thus $\mu(s)\le\sqrt{2s}+O((s+1)^{1/4})$. Conversely $T_{\sum t_i}\ge\sum T_{t_i}$ gives $\mu(s)\ge\sqrt{2s}$. With $r=n-T_t<t$, greedy has cost at most $t+\sqrt{2r}+O(t^{1/4})$.

Suppose all indices are at most $t-1$, with total cost $S$. If $S\ge2(t-1)$ the greedy competitor is cheaper for large $t$. Otherwise $S>t-1$ and the largest weight at this cost is at most $T_{t-1}+T_{S-(t-1)}$. This follows by transferring units from a smaller to a larger part until the latter reaches its cap. Consequently $S\ge t-1+\sqrt{2(r+t-1)}$. The difference $\sqrt{2(r+t-1)}-\sqrt{2r}$ is bounded below by a fixed positive multiple of $\sqrt t$ uniformly for $0\le r<t$, by rationalizing the difference. This beats the $O(t^{1/4})$ error. Recursing above the fixed cutoff proves the algorithm statement.

## Consequences for quadratic numerical semigroups

Let $S(a,b)$ have generators $at+bT_t$ with $a,b$ positive and coprime. For $a\to\infty$, writing $F$ for its Frobenius number and $g$ for its genus, the recurrence gives

$$F=ab+\sqrt2\,a^{3/2}+2^{3/4}a^{5/4}+O(a^{9/8}+b\sqrt a),$$

$$g=\frac{(a-1)(b-1)}2+\frac{2\sqrt2}{3}a^{3/2}+\frac{2^{15/4}}{15}a^{5/4}+O(a^{9/8}).$$

The constants implicit in the error bounds are absolute. The Frobenius expansion separates its second power correction whenever $b=o(a^{3/4})$.

**Proof.** Theorem 8.1 of Hashuga, Herbine and Jensen gives $F=\max_{n<a}(a\mu(n)+bn)-a$ and $g=(a-1)(b-1)/2+\sum_{n<a}\mu(n)$ outside a finite exceptional list. On the triangular block $n=T_t+r$, $0\le r<t$, one has $\mu(n)=t+\sqrt{2r}+O((r+1)^{1/4})$, absorbing finitely many initial exceptions. At $n<a$ this gives $\mu(n)\le\sqrt{2a}+2^{3/4}a^{1/4}+O(a^{1/8})$. At the end of the last complete block below $a$, the same expression is attained within $O(a^{1/8})$, since $t=\sqrt{2a}+O(1)$ and $r=t-1$. The loss in $bn$ is $O(b\sqrt a)$, proving the first formula. For the genus the sum of the block indices $t$ is $(2\sqrt2/3)a^{3/2}+O(a)$. In a full block the second term sums to $(2\sqrt2/3)t^{3/2}+O(\sqrt t)$. Summing over $t\le\sqrt{2a}+O(1)$ gives the displayed $a^{5/4}$ coefficient. The final partial block contributes $O(a^{3/4})$ to that term, and the errors from all $r^{1/4}$ terms sum to $O(a^{9/8})$.
