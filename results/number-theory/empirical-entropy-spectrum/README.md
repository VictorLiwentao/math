# How many different empirical Shannon entropies are there?

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Fix a sample size and the number of groups. As the sample grows, **almost every unordered vector of group counts is uniquely determined by its exact Shannon entropy** among vectors with that many groups. This statement uses the uniform distribution on integer partitions of fixed length. Rounded entropy measurements and labelled groups have different information content.

[Proof (PDF)](empirical-entropy-spectrum.pdf) · [LaTeX](empirical-entropy-spectrum.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

For $I$ fixed groups and sample size $N$, the number of distinct values is asymptotic to $N^{I-1}/(I!(I-1)!)$. Most partitions have a prime factor in each count that divides it exactly once and divides no other count. That prime’s exponent in the entropy code $\prod_i t_i^{t_i}$ reveals the count $t_i$ itself.

If the number of groups may vary, write $\sigma(N)$ for the count of distinct entropies. The logarithm of $\sigma(N)$ is asymptotic to $(2\pi/\sqrt{3})\sqrt{N/\log N}$. The manuscript also determines the first correction. It refutes the additive logarithmic error in Proposition 3.4 of the 2026 Stanford manuscript and confirms the underlying combinatorial lower bound. A multiplicative asymptotic for $\sigma(N)$ remains open.

Bradley K. Moon and Noah A. Rosenberg posed the unrestricted asymptotic question. Shoshana S. Elgart and Noah A. Rosenberg narrowed its leading logarithmic constant to within a factor of $\sqrt{2}$ and studied the fixed-group question. The new upper bound encodes a sample using one prime partition, its largest parts and its small-prime exponents. [Moon and Rosenberg, 2026](https://cs.uwaterloo.ca/journals/JIS/VOL29/Rosenberg/rosen5.html) · [Elgart and Rosenberg, 2026, §§3–5](https://surim.stanford.edu/sites/g/files/sbiybj26191/files/media/file/shoshana_elgart_wr_0.pdf)

**Significance estimate 73/100.** The fixed-group result gives a full counting asymptotic and explains why a single exact statistic can identify a typical unordered composition. The unrestricted result closes the gap in the leading constant and corrects the next scale. Independent mathematical review, priority review and Lean verification are pending.
