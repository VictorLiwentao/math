# Sharp concentration for convolution powers of log-concave densities

Wentao Li · December 1, 2026 · Prepared with assistance from OpenAI Codex

Zhen Fu and Jiange Li proved the reverse Rogozin inequality for two independent real log-concave variables in 2025. Their Theorem 3.4 matches each input to an exponential with the same maximum density. They raise the extension to three or more summands after Remark 1.3. The theorem below covers arbitrary convolution powers, arbitrary positive weights on independent copies, and different laws sharing a mode quantile. The final reduction gives an explicit remaining problem for different mode quantiles. [Original paper](https://arxiv.org/abs/2510.09206)

## Theorem

Let independent real random variables $X_1,\ldots,X_n$ have nondegenerate log-concave densities $f_i$ with maxima $M_i$. Take the upper semicontinuous representatives. Suppose modes $m_i$ can be chosen with the same $q=F_i(m_i)$, where $F_i$ denotes the distribution function. If $E_i$ are independent standard exponentials, then for every Rényi order $1\le p\le\infty$,

$$
h_p\!\left(\sum_{i=1}^n X_i\right)
\le h_p\!\left(\sum_{i=1}^n M_i^{-1} E_i\right).
$$

Here $h_1$ is differential Shannon entropy and $h_\infty(X)=-\log\|f_X\|_\infty$. Independent one-sided exponentials attain the comparison. Multiplication of each input by its own positive number preserves its mode quantile. In particular, if $f$ has maximum $M$, then for every $n\ge2$,

$$
\|f^{*n}\|_\infty\ \ge\ M\frac{(n-1)^{n-1}e^{-(n-1)}}{(n-1)!}.
$$

The right side is the peak of the gamma density with shape $n$ and rate $M$. The finite-order results match the *peaks* of the inputs. Fu and Li's folklore Conjecture 1.1 instead subtracts the Shannon entropy of the input.

## Proof

For one input write $Q=F^{-1}$ on $(0,1)$ and $I(u)=f(Q(u))$. Then $Q'=1/I$. The profile $I$ is concave. On each compact interior quantile interval it is locally absolutely continuous and $I'(u)=(\log f)'(Q(u))$ almost everywhere. This derivative is nonincreasing. The one-sided limits at the endpoints exist and are nonnegative, including at a jump from a positive endpoint value to zero outside the support.

If $q=F(m)$, the graph lies above both chords joining its maximum $M$ to zero at the endpoints. Consequently

$$
I(u)\ge J_q(u)=
\begin{cases}
 M u/q,&0<u<q,\\
 M(1-u)/(1-q),&q<u<1.
\end{cases}
$$

At $q=0$ or $1$ only the branch with a nonempty interval is used. For independent standard exponentials $E,E'$, the variable $L=M^{-1}((1-q)E-qE')$ has quantile profile $J_q$. For $0<q<1$ its density is $M\exp(Mx/q)$ to the left of zero and $M\exp(-Mx/(1-q))$ to the right, with left probability $q$. Thus the increasing transport from $X$ to $L$ expands every interval between quantiles. In other words, $T(Q(u))=Q_L(u)$ and $T(x)-x$ is nondecreasing, by integration of $1/J_q-1/I\ge0$.

We record the convolution step explicitly. If $K$ has a log-concave density and is independent of $X,L$, then among all intervals of a given length $s>0$ the greatest probability for $K+X$ is at least that for $K+L$. In fact $G(t)=\Pr(K\in[t,t+s])$ is continuous and unimodal by log-concavity, with a maximum at $t_0$. Fix a candidate interval $[a,a+s]$ for $K+L$. If $a-t_0$ lies in the interior of the range of $T$, choose $x_0$ with $T(x_0)=a-t_0$ and put $b=t_0+x_0$. For every $x$, the point $b-x$ lies between $t_0$ and $a-T(x)$. Hence $G(b-x)\ge G(a-T(x))$ and integration proves the comparison. For the only finite range endpoints of the exponential comparison maps (the one-sided cases), the same conclusion follows as follows. If $a-t_0$ is below the range of $T$, raising $a$ to the lower endpoint plus $t_0$ only increases $G(a-T(x))$ for every $x$. Approach this new $a$ by interior points, taking the supremum on the $K+X$ side and using dominated convergence on the other side. Above an upper endpoint the argument uses a decrease in $a$. For $n=1$ the comparison of interval probabilities follows immediately by contraction of pairs of quantiles.

Replace each summand in turn. At each replacement the sum of the others has a log-concave density by convolution. The resulting interval comparisons compose. For a log-concave density its greatest mass in a set of given length equals its greatest mass in an interval of that length, by interval superlevel sets. The original sum therefore majorizes the sum of the independent $L_i$. Majorization implies the entropy comparison for every $p\ge1$, by the convexity of $t\log t$ and $t^p$ for $p>1$, with the peak comparison obtained by shrinking interval lengths. Log-concave densities on the line have exponential tails and finite Shannon entropy. For $n=1$ the same conclusions hold.

With a common $q$, the sum of the $L_i$ has the law of $(1-q)U-qU'$, where $U=\sum_i E_i/M_i$ and $U'$ is an independent copy. The weighted entropic Rogers–Shephard theorem gives $h_p((1-q)U-qU')\le h_p(U)$ for all $p\ge1$, since $U$ is log-concave and the weights sum to one. The two endpoint cases follow by reflection. This proves the theorem. [Han, Zhan, Zhou and Zhu (2026), Theorem 3](https://arxiv.org/abs/2610.15716)

For the peak bound alone the last step has a short direct proof. Write $g$ for the density of $U$, $m$ for a mode and $P=g(m)$. For $0<q<1$, the difference density at $(1-2q)m$ is
$$
\int_{\mathbb R}g(m+qz)\,g(m+(1-q)z)\,dz\ge P\int_{\mathbb R}g(m+z)\,dz=P,
$$
by log-concavity in both factors. For identical peak values $M$, the reference sum has density $M^n x^{n-1}e^{-Mx}/(n-1)!$ on $x>0$. Differentiating gives the displayed sharp constant. This peak argument also appears in equation (53) of Han and coauthors.

## What remains for unrelated inputs

With specified $(M_i,q_i)$ the same proof *without its last step* identifies the exact maximum of each sum entropy, attained by independent asymmetric Laplace inputs with those parameters. To settle the full many-summand peak question it is thus necessary and sufficient to compare the peaks of the following two explicit laws for every choice of positive $c_i$ and $q_i\in[0,1]$,

$$
\sum_i c_i((1-q_i)E_i-q_i E_i')\quad\text{and}\quad \sum_i c_iE_i.
$$

All the exponentials here are independent. The desired peak of the first law is at least that of the second. Different $q_i$ prevent the common-copy argument in the theorem. No ordering for this remaining family is asserted.

## Priority and status

Fu and Li already proved the two-summand peak inequality without a common mode assumption and developed a transport argument for decreasing input densities. Interval expansion under quantile transport and its relation to convolution with a log-concave law belong to the classical theory of dispersive order. The asserted extension here combines the asymmetric exponential envelope with the weighted difference theorem for an arbitrary common mode quantile. Independent proof and priority review are pending. [Fu and Li](https://arxiv.org/abs/2510.09206) · [Lewis and Thompson, dispersivity and strong unimodality](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/dispersive-distributions-and-the-connection-between-dispersivity-and-strong-unimodality/AF0BA596D2A496AA181532EE313A4115)
