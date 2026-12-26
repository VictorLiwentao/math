# Exact profiles of the φ-mixing coefficients

## The question and what is new in the argument

Richard Bradley's [2005 survey, Question 7, p. 125](https://arxiv.org/pdf/math/0511078#page=19) asks about every nonincreasing sequence in [0,1]. The definition is directed, with the conditioning event in the past. The survey explicitly allows a nonzero limit in the surrounding discussion. On p. 124, consequence (1)(a) after Corollary 4.3 already excludes any limit strictly between 0 and 1/2. For example a constant sequence equal to 1/4 already answers the unrestricted yes/no question negatively.

The substantive claim here is exact sufficiency. Every other limit is possible with *every* nonincreasing approach to it, including any prescribed sequence tending to zero. There is no appeal to compactness of the set of mixing processes. The construction gives a specific law. The ergodic classification uses the additional known necessary restrictions on pp. 123–124.

[Zixuan He, 2026](https://doi.org/10.5281/zenodo.24701169) treats the two-lag example in the line immediately after Bradley's question and does so on four symbols. The general construction here uses a countable alphabet. The independent six-symbol result in Section 5 works for every length but does not improve He's alphabet for two lags. [Kontorovich, 2007](https://arxiv.org/abs/0711.0986) studies different, η-type coefficients. Searches included arXiv, DataCite, Crossref, GitHub, Palomar and Hexagon. We found no prior proof of general exact sufficiency. The search is incomplete, including rate limits on OpenAlex.

## Where a failure would matter

1. The past in equation (9), labelled “past” in the source, must not reveal the randomizers for unobserved replies. A stronger conditioning that reveals them could force a known bit and spoil the bound.
2. Hidden keys average out separately even when start indices have overlapping windows. Each reply uses a different key. Only the priorities enter neighboring win decisions.
3. The comparison fixes the same visible future inputs in both laws. It fixes the gap priorities only on the conditioned side. There are two potentially different factors. Their common submeasure has mass at least 1−c. Adding two separate variation bounds would give a weaker result.
4. The lower bound uses positive-probability conditioning events in finitely many layers at a time. The limit is taken only after forming the probabilities. Initial strings of ones require the height-one construction.
5. The order of the independent product and the countable encoding matters. The default symbols have a summable probability of failure, so the encoding loses no observable information outside a null set.

## Checks

Run `python3 verify.py` with Python 3.9 or later. The program uses exact integer and fractional arithmetic. It checks 95,173 local priority patterns, 149 weighted candidate tests, 18,200 two-response bounds, 512 finite product tests and 455 profile/lag cases. The separate script `python3 finite_check.py` checks 5,508 pairs of local product laws for the six-symbol refinement in Section 5. These finite checks cannot certify the limiting argument or arbitrary parameter values.

Run `pdflatex profiles.tex` twice to build the paper. No proof assistant was used.
