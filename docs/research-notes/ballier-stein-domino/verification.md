# Verification notes on ProofAtlas #495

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

For the six-color tile rules of Section 5, a color at the identity forces the colors along every generator edge. I tried all six root colors and propagated each assignment until every vertex was labeled or two forced colors disagreed.

| Quotient tested | Vertices | Legal colorings |
| --- | ---: | ---: |
| Square symmetry group used for growth alone | 8 | 0 |
| Symmetric group on three letters used for the tiling | 6 | 6 |
| Diagonal image retaining both marked maps | 24 | 6 |

Lean also proves these counts for the full sets of legal colorings and identifies the marked diagonal image. [Finite example](../../../lean/SolvedProblems/BallierSteinFiniteCheck.lean)

## Lean verification of Theorem 1

`BallierStein.Domino.theorem_one` proves the two-generator statement, the all-input decision equivalence, unbounded finite subgroup orders, and the finite-quotient property for every nonempty subshift of finite type. The decision procedure and the group in the theorem use the same computable sequence of marked HNN stages. [Theorem and procedure](../../../lean/SolvedProblems/BallierSteinDomino.lean)

The formal proof uses a finite system for frequencies of blocks on the base group and pairs of adjacent blocks across the stable letter. The layer averages above give a feasible real solution whenever a limit tiling exists. Exact rational elimination and matching on the edge-subgroup cosets turn feasibility into a finite-quotient tiling at that stage. The successor retains the selected marked quotient map. This proves both decisions without a separate appeal to the invariant-measure theorem for arbitrary virtually free groups. [Stage criterion](../../../lean/SolvedProblems/BallierSteinStageDecision.lean) · [Coset matching](../../../lean/SolvedProblems/BallierSteinHNN.lean) · [Layer averages](../../../lean/SolvedProblems/BallierSteinLayers.lean) · [Quotient retention](../../../lean/SolvedProblems/BallierSteinTrace.lean)

From `lean/`, run `lake build` followed by `lake env lean verification/BallierSteinExamples.lean`. The audit permits only `propext`, `Classical.choice`, and `Quot.sound`. The implementation enumerates finite group tables and permutations, so its running time can be large even on small inputs. [Executable checks and axiom audit](../../../lean/verification/BallierSteinExamples.lean)

Both the main proof and the finite coloring calculation passed a kernel replay with their imports in fresh environments. To reproduce those checks, run the following from `lean/` after the build.

```sh
lake env leanchecker --fresh SolvedProblems.BallierSteinDomino
lake env leanchecker --fresh SolvedProblems.BallierSteinFiniteCheck
```
