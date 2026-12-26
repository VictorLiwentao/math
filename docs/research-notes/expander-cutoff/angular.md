# A commutator criterion for cutoff

This argument uses the field, notation, and hypotheses of the [entropy-profile draft](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/expander-cutoff). It gives an additional criterion. It does not settle #417 in general.

Put $Q_r=K_{nr}$ and $F_r(x,y)=\min(2,-n^{-1}\log Q_r(x,y))$ for $r>0$. The logarithm is taken entrywise. Let
$$
 D_N(u,a)={1\over N}\sum_{x,y}Q_{u-a}(x,y)
  \left({(Q_a F_u-F_u Q_a)(x,y)\over a}\right)^2,
 \qquad 0<a<u.
$$
Suppose for almost every $u>0$,
$$
 \liminf_{a\downarrow0}\limsup_N D_N(u,a)=0.
$$
Then the sequence exhibits cutoff. In particular this holds if each graph admits a transitive automorphism group whose invariant matrices commute, or if an automorphism interchanges every pair of vertices. More generally the hypothesis holds if under the joint distribution of a uniform start and endpoint after $u-a$ units of scaled time, such an interchange is possible with probability tending to one for each sufficiently small fixed $a>0$.

### Proof

Take any subsequential limit field $h(s,t)$ along paths of the stationary walk. This is almost surely Lipschitz in the two endpoints, bounded between zero and one, stationary, and independent on disjoint intervals. Bounded truncations of the original surprises converge jointly to this field at all fixed times. For real times this follows by enlarging and shrinking intervals to rational endpoints and using the asymptotic monotonicity estimate from the draft, which applies also to each fixed real quadruple.

Fix $u>0$ such that $h$ is differentiable at $(0,u)$ almost surely. Almost every $u$ is eligible by Rademacher's theorem, Fubini and stationarity. Set
$$
 U_a=h(-a,u-a),\quad V_a=h(0,u),\quad
 Y=-(\partial_s+\partial_t)h(0,u).
$$
Then $(U_a-V_a)/a\to Y$ almost surely and in squared mean. Furthermore $Y$ is approximable in squared mean by observations of the common interior of the two intervals. Indeed
$$
 Y_a^*=\frac{h(0,u-2a)-h(a,u-a)}a
 \longrightarrow Y
$$
by differentiability and the same Lipschitz bound for $0<a<u/2$.

Let $U_{N,a},V_{N,a},Y_{N,a}^*$ be obtained using $F$ on the stationary finite walk at the same scaled endpoints. Conditional on the path in $[0,u-a]$ with endpoints $x,y$, the conditional expectation of $(U_{N,a}-V_{N,a})/a$ equals $(Q_a F_u-F_uQ_a)(x,y)/a$ by the Markov property and reversibility. The interior observation $Y_{N,a}^*$ is measurable for this conditioning. Thus
$$
 \mathbb E Y_{N,a}^*\frac{U_{N,a}-V_{N,a}}a
 \le (\mathbb E|Y_{N,a}^*|^2)^{1/2}D_N(u,a)^{1/2}.
$$
Pass to the limit in $N$ at fixed $a$ by boundedness, and then take a sequence $a\downarrow0$ along the lower limit. This gives $\mathbb E Y^2=0$. For almost every $u$, the stationary Lipschitz path $s\mapsto h(s,s+u)$ therefore has derivative zero almost everywhere almost surely. Its values are constant in $s$, and independence on disjoint intervals makes that constant deterministic. Continuity extends the conclusion to every $u$. The saturation time is deterministic, proving cutoff by the total variation conclusion of the entropy-profile draft.

For the stated symmetry conditions $Q_a$ and $F_u$ are both invariant symmetric matrices. If the pair $(x,y)$ is interchanged by an automorphism, then $(Q_aF_u)(x,y)=(Q_aF_u)(y,x)=(F_uQ_a)(x,y)$. Otherwise each term is bounded by two, enough for the last assertion at fixed $a$.
