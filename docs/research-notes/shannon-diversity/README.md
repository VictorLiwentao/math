# The exponential growth rate of the empirical Shannon entropy spectrum

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Bradley K. Moon and Noah A. Rosenberg asked for a precise asymptotic for the number $\sigma(N)$ of distinct Shannon entropy values of integer samples of size $N$. They give a prime-partition lower bound and an unrestricted-partition upper bound. The argument here determines the leading term of the logarithm. A ratio asymptotic for $\sigma(N)$ itself remains open. [Moon and Rosenberg, 2026, §§5–6](https://cs.uwaterloo.ca/journals/JIS/VOL29/Rosenberg/rosen5.pdf) · [OEIS A383683](https://oeis.org/A383683)

## Theorem

With natural logarithms,

$$\log\sigma(N)\sim\frac{2\pi}{\sqrt 3}\sqrt{\frac{N}{\log N}}.$$

More precisely, let $Q(N)$ count prime partitions of all integers from 0 through $N$, including the empty partition. Then

$$0\le \log\sigma(N)-\log Q(N)=O(N^{1/3}\log(2N)).$$

## Proof

If the nonzero sample counts are $t_1,\ldots,t_s$, then the entropy is $\log N-(1/N)\log\prod_i t_i^{t_i}$. By unique factorization, distinct entropy values correspond precisely to distinct vectors $v_p=\sum_i t_i\nu_p(t_i)$, one coordinate per prime. Take a prime partition of any weight at most $N$ and pad it to $N$ with ones. Its vector uniquely records each prime multiplicity as $v_p/p$. This proves $Q(N)\le\sigma(N)$.

Set $Y=N^{1/3}$. Record all parts $t>Y^2$ in a list padded by zeroes in a fixed order. There are at most $N^{1/3}$ such parts, hence at most $(N+1)^{\lfloor N^{1/3}\rfloor}$ lists. Remove their known contributions. Among the remaining parts record the coordinates for all primes $p\le Y$. Each is at most $N\log_2 N$, so these data have $\exp(O(N^{1/3}\log(2N)))$ possibilities.

Each remaining part $t\le Y^2$ contains at most one prime factor $p>Y$, counted with multiplicity. If present, it contributes exactly $t$ to $v_p$, so the large-prime coordinates satisfy $v_p=p b_p$ and $\sum_{p>Y}p b_p\le N$. The vector $(b_p)$ specifies a prime partition of weight at most $N$. Together these three records recover the whole entropy vector. Multiplying the respective bounds proves the inequality.

The classical logarithmic prime-partition asymptotic is $\log p_{\rm prime}(u)\sim(2\pi/\sqrt3)\sqrt{u/\log u}$. It gives the same equivalent for $\log Q(N)$ by bounding the sum between its last term and $(N+1)$ times its largest term and using eventual monotonicity of $\sqrt{u/\log u}$. The error $O(N^{1/3}\log(2N))$ is of smaller order than the leading term. [Vaughan, *On the number of partitions into primes*](https://doi.org/10.1007/s11139-007-9037-5)

The authors’ prime-partition lower bound already gives the leading constant from below. The contribution here is the matching upper bound. Searches by paper title, sequence number and entropy-spectrum terminology found no earlier matching result. Independent review is pending. This note is outside the solved catalogue because the source asks for the asymptotic of the count itself.
