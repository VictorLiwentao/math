# Verification notes on ProofAtlas #495

> These checks refer to the [previous manuscript](https://github.com/VictorLiwentao/math/blob/c6773c12f64c4e964566fd458f604cbb0d9e7ad8/docs/research-notes/ballier-stein-domino/domino.pdf). The [current edition](domino.pdf) documents its formalization separately.

December 8, 2026. This is a second check by the assistant that drafted the manuscript. It records a direct argument for the negative branch and the extent of the finite computation. The complete research argument is in [domino.pdf](domino.pdf).

## What the conjecture quantifies over

Conjecture 1.3 in the published Ballier–Stein paper quantifies over **finitely generated** groups. The constructed group has the two marked generators $a,t$. Its infinite presentation is consistent with that hypothesis. [Original paper](https://arxiv.org/abs/1311.4222)

## Why a positive witness survives the infinite limit

Let $L$ be the free group on the two marks and write $H_i=L/N_i$. The transition maps are marked epimorphisms, so $N_i\subseteq N_{i+1}$ and the limit is $L/\bigcup_i N_i$. If a finite tiling quotient is selected at stage $i$, write it as $L/M$. The product construction retains the *marked map* to this quotient. At the next stage it retains the preceding product map, through which the selected map factors. Induction gives $N_j\subseteq M$ for every $j\ge i$, and the inclusions of the $N_j$ give the same for earlier stages. Thus $\bigcup_j N_j\subseteq M$. The finite quotient coloring pulls back to the limit with exactly the prescribed word offsets.

## A direct check on negative answers

Use the finite subgroup $K_n=\langle a,tat^{-1},\ldots,t^nat^{-n}\rangle$ from the construction. Define
$$
E_n=\bigcup_{j=0}^{n}K_n t^j.
$$
The exponent homomorphism to the integers makes these layers disjoint. For $0\le j\le n$ one has $t^jat^{-j}\in K_n$, so right multiplication by $a$ preserves each layer. Right multiplication by $t$ drops one layer and adds one. Consequently
$$
  E_n a=E_n,\qquad
  \frac{|E_n t\mathbin{\triangle}E_n|}{|E_n|}=\frac{2}{n+1}.
$$
The same bound holds for $t^{-1}$. Telescoping gives $|E_n w\mathbin{\triangle}E_n|/|E_n|\to0$ for every fixed word $w$.

Suppose a tiling $x$ exists on the limit $G$ for the rules considered at stage $i$. For each $u\in E_n$ read a configuration of $H_i$ by assigning to $h$ the letter $x(u\pi_i(h))$, where $\pi_i:H_i\to G$ is the marked map. Every configuration read this way obeys the rules. Sample $u$ uniformly. The resulting finite-pattern frequencies satisfy normalization, consistency and all forbidden-pattern equations exactly. For a translation by a fixed word $w$, the error in the corresponding translation equation is at most $|E_n\pi_i(w)\mathbin{\triangle}E_n|/|E_n|$.

A negative answer is issued on finding a *finite* infeasible system of these equations. If a tiling existed, the frequency vectors on precisely those finitely many coordinates would have a convergent subsequence in a finite-dimensional cube. Its limit would satisfy every equation of that system exactly. This contradicts infeasibility. This checks the negative answer directly from finite averages.

## Why each stage terminates

The positive search enumerates finite quotient tilings using the finite presentation of that stage. The negative search enumerates infeasible finite systems of cylinder equations using the word algorithm for the stage. If every finite system is feasible, compactness and consistency give an invariant probability on the stage shift. Restricting to a finite-index free subgroup preserves its finite-type description by grouping finitely many cosets into the alphabet. Rational edge frequencies on a free basis are realized by permutations of a finite set, as in Lemma 2 of the draft. Decoding gives a finite-index stabilizer in the stage group. Its normal core provides the finite quotient sought by the positive search. This uses the effective data of the current stage only. [Bowen, Theorem 3.4](https://arxiv.org/abs/math/0304344)

## Finite computation and its scope

For the six-color tile rules of Section 3, a color at the identity forces the colors along every generator edge. I tried all six root colors and propagated each assignment until every vertex was labeled or two forced colors disagreed.

| Quotient tested | Vertices | Legal colorings |
| --- | ---: | ---: |
| Square symmetry group used for growth alone | 8 | 0 |
| Symmetric group on three letters used for the tiling | 6 | 6 |
| Diagonal image retaining both marked maps | 24 | 6 |

This finite calculation illustrates how the construction preserves quotient maps. The Lean proof establishes the decision theorem for every finite input, as well as the finite-quotient conclusion. [Formal proof and reproducible checks](https://github.com/VictorLiwentao/ballier-stein-domino/tree/v1.0.0) · [Lean verification notes](https://github.com/VictorLiwentao/ballier-stein-domino/blob/v1.0.0/paper/verification.md#lean-verification-of-theorem-1)

## Profinite completion and Lean scope

The December 10, 2026 revision proves that every finite marked quotient of the constructed group factors through a retained quotient $Q_i$. The inverse limit of these quotients is therefore canonically isomorphic to the profinite completion. This corollary has a written proof.

The registered Lean declaration verifies the two-generator counterexample, the executable decider and its correctness for all encoded inputs, unbounded finite subgroup orders, absence of a finite-index free subgroup, and existence of finite-quotient colorings for all nonempty subshifts of finite type. The cofinality and inverse-limit assertions are outside its statement. [Registered Lean theorem](https://github.com/VictorLiwentao/ballier-stein-domino/blob/5f3ce24677e0e795e9d90960bc385214322f0c6f/Solution.lean) · [Palomar, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000046)
