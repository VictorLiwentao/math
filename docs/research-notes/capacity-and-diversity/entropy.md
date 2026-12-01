# Different one-sided laws in the reverse entropy-power question

Suppose $X,Y$ are independent, each with a nonincreasing log-concave density on a right half-line. Translating their endpoints to zero does not affect the entropies. Then

$$e^{h(X-Y)}\le e^{h(X)}+e^{h(Y)}.$$

For the survival function $S_X$, log-concavity and $S_X(0)=1$ give $S_X(y+t)/S_X(y)\le S_X(t)$ whenever $S_X(y)>0$. Indeed the increments of $\log S_X$ of length $t$ decrease with their starting point. Log-concavity of the survival function follows by integrating the log-concave density on translated half-lines. Thus the residual life $X-y$ conditional on $X\ge y$ is stochastically dominated by $X$. Conditional on $D=X-Y\ge0$, the law of $D$ is a mixture of these residual-life laws, so it is also stochastically dominated by $X$.

Since $-\log f_X$ is nondecreasing on the support, the relative-entropy inequality gives $h(D\mid D\ge0)\le\mathbb E[-\log f_X(D)\mid D\ge0]\le h(X)$. Stochastic domination puts the conditional law inside the support of $X$ and permits this bound by truncation. Each nondegenerate one-sided log-concave density here is bounded and has finite entropy. Interchanging $X,Y$ treats $-D$ on $D<0$. With $p=P(D\ge0)$ the sign decomposition gives

$$h(D)\le H_{\rm bin}(p)+p h(X)+(1-p)h(Y)\le\log(e^{h(X)}+e^{h(Y)}).$$

For exponentials of means $a,b$, the sign probability is $a/(a+b)$ and both residual-life comparisons are equalities. This settles a class of distinct laws. Equation (60) asks about arbitrary log-concave densities on the line. [Han, Zhan, Zhou and Zhu, Section VIII-A](https://arxiv.org/abs/2610.15716)
