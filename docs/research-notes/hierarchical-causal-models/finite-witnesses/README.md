# Finite witnesses for global identification in hierarchical causal models

Wentao Li and ChatGPT (OpenAI) · Research draft · December 25, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact scope](target.json) · [Example checker](check.py) · [BibTeX](citation.bib)

## What is decided

Could two hierarchical causal models have exactly the same observations and still predict different answers under intervention? This is the **global** question. Neither the common population nor a bound on its support is supplied.

For a finite graph with fixed finite alphabets, the proposed procedure decides this question when every observed subunit has observed subunit parents and the support conditions of Section 1 hold. Hidden unit causes are allowed. There is no restriction on the original distributions of the random tables. Sections 4 and 5 extend the decision result to subunit leaves with arbitrary standard Borel output spaces and finitely supported assigned rows, or with interval outputs and piecewise polynomial policy densities plus atoms. Section 6 also permits certain hidden subunit parents to be eliminated.

Section 7 allows countable alphabets throughout the subunit graph. For laws of unit values and within-unit marginal measures, global identification is co-computably-enumerable complete on promised feasible computable inputs. For one varying intervention coin, the set of identified biases is either finite or the entire open interval. The argument does not extend to asking for the mass of a preassigned atom of a random measure.

The proof changes the common observation while preserving both answers. The procedure does not decide identification at a prescribed population. The unrestricted question also allows hidden subunit parents outside Section 6, variable latent cardinalities and more general interventions.

## How this connects to earlier work

[Weinstein and Blei, JMLR 2026, p. 36](https://www.jmlr.org/papers/volume27/25-0899/25-0899.pdf#page=36) ask for a complete method that respects deterministic marginal constraints. [Zhenyu Sun, Hexagon 2612.07836v1](https://hexagonmath.org/2612.07836v1) gives a general countable-tree criterion and a terminating procedure under a support bound. Section 6 explicitly raises the finite-alphabet global decision question without such a bound. This paper obtains a bound from the graph under the observation condition above. Sun’s criterion supplies the Borel reconstruction in Section 3. His Proposition 6.1 supplies the lower bound on decision complexity matched by our Section 7 upper bound.

## Where to check the argument

- **Lemma 2.1.** Freeze a complete path of the unit variables. Write each model's likelihood using a common product reference. Compress that reference in one coordinate, retaining the normalization functions from both models. The selected sections preserve equality almost everywhere in every remaining coordinate.
- **Theorem 1.1.** Compress the observed table coordinates first. Only after that can one treat all visible probabilities as a finite vector of constraints on the hidden tables.
- **Corollary 3.1.** Equate the response vectors at every pair of identical marginal inputs to a unit node, including across regimes. Allowing the path history to enter separately could produce invalid witnesses.
- **Theorem 5.1.** An orthogonal projector records all linear relations among row measures. Lemma 5.2 uses repeated face restriction and a higher-degree tie breaker to obtain algebraic witnesses with boundedly many intervals.
- **Theorem 7.1.** Keep a pair of compressed witnesses and transport the assigned tables. Distinct unit inputs must remain distinct, while splitting a formerly equal input preserves consistency.
- **Theorem 7.2.** Test which marginal equalities hold for every possible free table. A simultaneous convex perturbation preserves all distinctions that can occur.

## Reproduction

Run the following from this directory with Python 3 and pdfLaTeX.

~~~sh
sha256sum -c SHA256SUMS
python3 check.py
sh build.sh
~~~

The checker uses rational arithmetic on discrete versions of the two-table example in Section 2. It verifies observational equality and the two answers after each compression. One test reduces 35 × 33 table choices to 4 × 3 while preserving the exact difference 17/1944. A separate check verifies the binary-unit example from Section 7. The script does not implement full quantifier elimination or verify the general proof. The result is a written research draft.

[Both papers on hierarchical causal models](../) · [Research notes](../../../../#other-research-notes)
