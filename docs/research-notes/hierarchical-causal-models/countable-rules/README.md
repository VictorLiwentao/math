# Identification in hierarchical causal models

[All causal inference notes](../) · [Fixed-graph argument](../../packing-and-sequences/identification.pdf)

**Scope.** A countable proof rule may require transfinite stages. A terminating identification algorithm would have to meet a stronger requirement. Compare [Sun, Sections 3–6](https://hexagonmath.org/2612.07836v1) on countable rules and decision procedures. The earlier literature discussion below records the search made at the time of drafting.

Research draft for Wentao Li • ChatGPT (OpenAI) • December 25, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact target and status at retrieval](target.json)

## What the argument would establish

A population can reveal the full distribution of every group's observable subunit distribution. Even then the observational data may admit different predictions after intervention. The paper gives a procedure using countable ordinal stages to separate the two cases. The procedure either recovers a formula in observable quantities or extracts two compatible models with different causal answers. It keeps the actual marginal maps in the hierarchical model.

The sharp obstruction is that deciding which outcome holds can encode whether a tree on the natural numbers has an infinite branch. There is no always-halting algorithm for the unrestricted specified-query problem under the input conventions of the paper.

| Question | Information that varies | Section and result |
|---|---|---|
| Does a causal answer follow for every compatible population on the graph? | A transfer between two masses of a subunit assignment on a countable alphabet | §3.2. The index set is Π¹₁-complete. A pair of causal answers can be 2/3 and 1/3 at identical observations. |
| Does a causal answer follow at one supplied population? | Only the observed law, in a graph with five binary variables and one fixed hard intervention | §§4.1–4.2. Lemma 4.1 gives the entire attainable set. A negative instance has a gap of at least 1/32. |
| Can even the population be fixed? | One rational Bernoulli parameter, with six binary variables | §4.3. Corollary 4.2 gives a Π¹₁-complete set of questions at the same computably generated population. |
| What if an unrestricted policy query asks for an ordinary binary mean? | A coin formula on a countable domain | §7. A direct halting reduction already precludes a total decision program. This part builds on the December 24 note. |
| Where is the positive method? | A graph, specified intervention and target | §§5–6. Theorem 1.1 constructs the observable formula. §6.3 shows explicitly how a deterministic constraint can restore identification. |

## What to inspect before calling this a full resolution

The [primary question on page 36](https://www.jmlr.org/papers/volume27/25-0899/25-0899.pdf#page=36) does not specify a machine input language. [ProofAtlas #485](https://www.proofatlas.ai/open-problems/#problem-complete-identification-for-hierarchical-causal-models) describes a complete method and says a positive answer would decide identification and return a functional. Its cited paper permits a specified subunit policy conditional on subunit parents. We address those quantifiers. The graph-level hardness uses countable alphabets or policies on them. In the all-binary proofs, identification is tested at a supplied law. They do not establish undecidability of the graph-only problem with finite rational tables. A rule that works uniformly for every possible policy at once is also a different question.

1. **Flow.** In Lemma 2.1 the reserves pay for a prefix of any size. They prevent a spurious compactness argument at unbounded branching. Nonzero signed flow always has a nonzero child.
2. **Full observation.** In §3 match entire random subunit laws. In §4 the random test index is drawn once per unit via the bias of Z. Positive treatment probability conditional on the hidden bias transfers the treated calibration to untreated units.
3. **Convergence.** §4.2 verifies the direction and integrability of the required KL divergence. A decoder that guessed deterministically too early could have infinite divergence.
4. **No extra models.** In Proposition 5.2 check that a single mechanism code serves both regimes, including all finite-size probes. The countable input-law mixture in Lemma 5.1 is essential.
5. **Output.** The well-founded tree supplies a formula by the separation recursion. Its validity test can require transfinite pruning. The claim of completeness is mathematical. The paper separately proves that a total finite implementation is impossible on its unrestricted input class.

This is a proposed proof. The checks below test finite consequences. There has been no Lean replay or outside review of this draft. No ProofAtlas status change or publication is claimed.

## Reproduce

Python 3.12 with only the standard library and a pdfLaTeX installation with the packages in paper.tex suffice.

~~~sh
sha256sum -c SHA256SUMS
python3 check.py | diff -u check.txt -
python3 check_mean.py | diff -u mean.txt -
python3 population.py | diff -u sampler.txt -
sh build.sh
~~~

* [check.py](check.py) checks 676 finite trees with both free and closed boundaries, finite observation equality, the two policy assignments and 343 finite instances of the separation rule. A free terminal row models the option to continue. A finite tree itself never has an infinite branch. Truncation renormalizes level weights and uses a uniform binary child law.
* [check_mean.py](check_mean.py) checks the uniform binary-mean identity on 625 policies by exact enumeration of the finite models, reusing the December 24 checker.
* [population.py](population.py) gives an explicit program for drawing the fixed population of Corollary 4.2 in its baseline realization. Run draw with an object supplying fair random bits via getrandbits. Biases are stored as a pair of base and exponent, representing the base plus two to the negative exponent. None means no correction. The deterministic test uses a seeded pseudorandom source. This is a reference algorithm for computability. The primitive recursive programs that occur in tests can demand extremely large resources, and a machine with limited memory or a bounded recursion stack can run out. No decision procedure for identification is embedded in the sampler.

## Prior work and scope of the search

The December 25 search checked the current ProofAtlas entry, the [JMLR model definitions](https://www.jmlr.org/papers/v27/25-0899.html), [Aiad et al.](https://arxiv.org/abs/2608.24500) and targeted public metadata in arXiv, DataCite and Crossref. The Aiad pipeline uses symbolic causal identification. [Blaschke](https://doi.org/10.5281/zenodo.25581234) concerns causal data fusion with multiple tables. [Toy](https://doi.org/10.5281/zenodo.25109774) concerns partial-scope tensor settings. Those abstracts do not supply the same HCM theorem. Descriptive-set separation and the well-foundedness benchmark are classical. The contributions to evaluate are the HCM coding and the reductions. The search does not establish priority.
