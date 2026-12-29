# Near-extremal degree laws in exchangeable online matching

[Research notes](../) · [Random-order model · December 24, entry 452](https://github.com/VictorLiwentao/proofatlas-research-notes#december-24-edition)

Wentao Li and ChatGPT (OpenAI) · Research draft · December 25, 2026

[Paper](paper.pdf) · [TeX source](paper.tex) · [Exact small-instance checks](check.py) · [Check output](checks.txt)

## Scope and proposed results

Each arrival is independent and has a neighborhood law invariant under permutations of the offline bins. Either the number of arrivals is fixed or it is an independent Poisson variable. The objective is the ratio of expected matching sizes. The proofs allow arbitrary positive loads and varying degree laws. In the hashing formulation a degree counts all draws, including repetitions.

* Theorem A characterizes the possible degree intensities of every sequence approaching the worst ratio. It gives an optimal logarithmic bound on their ℓ¹ distance from the extremal law.
* Theorem B gives the first-order correction to the worst ratio at a fixed number of offline bins. It identifies the coefficients by Gaussian variational problems and proves a strict inequality between them. Section 7 bounds the error of finite linear programming approximations. The paper makes no claim to have numerically evaluated either constant.
* Proposition 2.1 expresses the fixed-count offline optimum as an expected minimum over cuts with dependent uniform spacings. It uses the Poisson identity of Dütting, Feldman and Molina.

This is **not a solution of ProofAtlas #452**, which allows an arbitrary adversarially fixed graph with the online vertices in random order. In that model the offers can be dependent, and relabeling offline vertices can change their law. Neither the greedy optimality argument nor the cut reduction applies in that generality.

## Prior work and dependence

1. [Chierichetti, Giacchini, Panconesi and Vattani, ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.58), [conference PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.58/LIPIcs.ICALP.2025.58.pdf), [full version](https://arxiv.org/abs/2504.14251v2). Section 1 defines the ratio using expectations. Definition 1 gives independent uniform sampling with replacement. Definition 8 specifies the degree law. Theorems 9, 14 and 15 give the online upper bound and the matching offline example. Theorem 21 studies increasing the first altered degree mass under near-complete offline matching. Theorem 27 compares their family of truncated laws. Section 8 asks whether the bound is tight in four models. Case (i) concerns irregular cuckoo hashing. Case (iv) concerns arbitrary graphs in random order.
2. [Dütting, Feldman and Molina, Optimal Online Stochastic Matching, v2](https://arxiv.org/abs/2610.19866v2), first posted October 14, revised December 17, 2026. Theorem 1.1 already gives the sharp constant for known i.i.d. and Poisson laws, including all finite sizes. In the symmetric case greedy is optimal without knowing the law, so this also answers the 2025 question (i). The paper here claims no priority for the limiting competitive ratio. Our proof invokes their Theorems 1.1 and 3.1 and adapts the generating-function argument in their Proposition 5.1. Their Theorem J.1 on unknown laws concerns a broader class than permutation-invariant laws.
3. [Feldman and Molina, Online Weighted Stochastic Matching, v1](https://arxiv.org/abs/2612.37654v1), December 22, 2026. Theorems 1.2 and 1.3, Section 4 and Appendix E address weighted exchangeable matching and its order of finite-size correction, with a different limiting constant around 0.70131. Appendix A gives another derivation of the unweighted upper example. Their use of random cuts is a close precursor of the argument here.
4. [Xu, Online Stochastic Matching, v1](https://arxiv.org/abs/2612.22276v1), December 14, 2026, develops a shortfall condition and aggregate stability in service rates, with an application to integral Poisson rates. We use a different notion of stability which controls the complete sequence of positive degree intensities.
5. [Luby, LT Codes](https://doi.org/10.1109/SFCS.2002.1181950), Definition 9, gives the finite ideal soliton distribution whose limit is the degree law. [Dietzfelbinger and Rink](https://arxiv.org/abs/1203.1506) study optimal degree distributions under a prescribed mean for the probability of a left-perfect matching. That objective differs from the ratio studied here.

I checked the conference paper, the full version and the above preprints, and searched arXiv, DataCite, Crossref, Hexagon and the Semantic Scholar citation record for the ICALP paper. Search terms included “irregular cuckoo hashing”, “online stochastic matching” with “exchangeable”, “stability”, “extremal” or “0.8206”, and “cuckoo hashing” with “degree distribution”. OpenAlex requests did not yield usable results, and some further Semantic Scholar requests were rate-limited. I found no earlier statement of the complete degree-law modulus or the two first-order variational constants in the checked sources. This is a limited search and does not establish priority. No independent peer review or formal proof is claimed.

## Audit points

* At a tie the greedy and comparison policies may use different occupied sets. Symmetry equates their probabilities of a hit, and one-step increments are zero or one.
* In Proposition 2.1 the total-work Poisson process has rate a/m. After conditioning on r points below m, cuts beyond r cannot lower the minimum. Comparing the coefficient at m uses **m−1** interior points. This shift is essential.
* The estimate for the greedy mean uses the second moment of the occupied fraction first, followed by Taylor expansion away from the singular endpoint. It gives an error of order 1/n there, which is smaller than the first correction.
* Lemma 4.1 includes an endpoint convention for the integral operator. A fixed count with m less than n can occur near equality only if the limiting n/m is one. The deterministic bound at the endpoint in that case has zero bridge noise.
* Equation (9) compares the offline optimum using only the relevant cuts. The matching upper construction adds an arbitrarily high continuous penalty on the omitted open interval and approximates it by fixed polynomials before passing to large n.
* The positive mass at the isolated endpoint in Lemma 4.2 makes both positivity and strict comparison possible. The argument controls all potentials in a bounded sublevel set of the objective.
* The logarithmic lower example moves every degree above a cutoff from d to 2d. It changes an order 1/k tail at cutoff k, while its effect on the greedy curve up to c is exponentially small in k.

## Reproduction

Run the following in this folder with a current TeX Live and Python 3.10 or later.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
python3 check.py
sha256sum -c SHA256SUMS
```

The script uses rational arithmetic. It enumerates possible offers and all reachable occupied sets in 96 parameter tests with up to four bins and three arrivals. It separately integrates the minimum of the proposed affine cuts by interval and polygon clipping on the simplex of spacings, and checks the greedy transition equation. A second test checks 860 summation-by-parts identities including both endpoints. The small cases do not verify the limiting arguments. The PDF checksum may depend on the TeX distribution.
