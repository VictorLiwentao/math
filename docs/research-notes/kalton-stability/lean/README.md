# Stable metrics on separable reflexive Banach spaces

This Lean project checks both parts of Theorem A. See [the axiom report](audit.log) for the definitions and result types. The mathematical sources are N. J. Kalton, [Coarse and uniform embeddings into reflexive spaces](https://doi.org/10.1093/qmath/ham018), Problems 6.1 and 6.2, and the accompanying manuscript by Wentao Li and ChatGPT (OpenAI), December 25, 2026. ChatGPT produced the formalization.

## Reproduce

Use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`, pinned in the toolchain and manifest. On a machine with elan and git, from this directory run

```sh
lake exe cache get
bash verify.sh
```

This builds the library, prints the declarations and their dependencies on axioms, then replays the project modules from their imports with Lean's kernel. To recheck the transitive declaration dependencies of both results with the Rust implementation Nanoda, run `bash verify.sh --nanoda`. The configuration permits only `propext`, `Classical.choice` and `Quot.sound`. This optional step requires `leanexport` and `nanoda_bin` on the Lake environment path. The ordinary build and audit use just Lean and Mathlib.

## The exact claim

* [Kalton.Stable and Kalton.Coarse](Kalton/Embedding.lean) use the actual metric via `dist`. Stability quantifies over arbitrary bounded sequences and both ultrafilters, including principal ones. The inner sequences of distances and their ultralimits are bounded by the triangle inequality. Coarse control is by monotone functions, the lower one tending to infinity.
* [Kalton.embedding](Kalton/Scalars.lean) takes a real or complex separable normed space and the surjectivity of its canonical injection into its bidual, the definition of reflexivity. It constructs a metric space and a bijection onto it. The distances are between one third and one times the original distances on all pairs. The declaration also gives both Lipschitz bounds, coarse control and uniform embeddings of the entire space and its closed unit ball. [Kalton.separable_reflexive](Kalton/Embedding.lean) is the real proof. Completion need not be an input since surjectivity suffices.
* [Kalton.optimal](Kalton/Sharp.lean) gives a complete separable reflexive real space linearly homeomorphic to real square-summable sequences. For every stable target, every map of the closed unit ball with positive lower and upper bounds c and C has 3c ≤ C. There is no surjectivity or linearity requirement on the competing map.

## Proof map

| Part of the paper | Lean declarations and implementation |
| --- | --- |
| Weak limits and dual separability | [Basic](Kalton/Basic.lean) proves `dual_limit`, `Reflexive.weak_limit`, `Reflexive.separable` using real ultralimits and separation of a closed span. |
| Lemma 3.1 | [Cells](Kalton/Cells.lean) proves `layer_finer`, `layer_inherit`, `layer_eval` and `rep_norm`. It uses finite initial families of closed-ball constraints in place of the weighted potential. |
| Equations (3.1)–(3.3) and the triangle inequality | [Directed](Kalton/Directed.lean) takes an infimum over finite levels. `level_approx` is uniform in the first argument, so this gives the same value as adjoining infinity. |
| Lemma 4.1 | [Moving](Kalton/Moving.lean) proves `support`, `support_tail` and `moving_level`. Finite levels and the tail are treated separately. The changing indices require no countable intersection of large sets. |
| Proposition 2.2 | [Clamp](Kalton/Clamp.lean) proves `Middle.clip`, `locked_sup`, `locked_lim` and `Locked.separate`. The increasing supremum uses the starting value d/3. The fixed-point test replaces the endpoint-gap formula. |
| Lemma 2.1 and stability | [Assemble](Kalton/Assemble.lean) proves `dist_middle`, `thresholds` and `dist_stable`. The two iterated limits are fixed by all the same finite clamps. If they differed, every anchor would leave a common gap, contradicting the weak-center estimates. |
| Sharpness | [Example](Kalton/Example.lean) builds a graph norm. [Sharp](Kalton/Sharp.lean) proves `far`, `near`, `obstruction` and `optimal`. It uses a single real ℓ² with scalar, odd and positive even coordinates. |

The code establishes the stated embedding and optimum. It does not encode the literature survey, the alternate potential argument, or the two further corollaries that invoke other papers. Successful replay establishes the Lean statements. It does not establish novelty or constitute external mathematical review.
