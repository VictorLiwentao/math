# Scope and proof audit

## Statements checked

* In the 2005 Rohde–Schramm paper the primary problem uses a square, an offset dual grid and the weight at the self-dual point for 0 < q < 4. The square is dealt with in Section 6 including Euclidean distance to the two connected embedded graphs. We use the common bounding square of the two grids. Cutting a medial strand off at the primal bounding box could delete portions of the curve along the outer dual wire.
* In Schramm’s ICM problem the phrase is “appropriate boundary conditions”. The paper gives specified Dobrushin boundary conditions and an exact access criterion for bounded sequences with Jordan kernel.
* Duminil-Copin uses compact convergence of interior conformal maps in Section 6 and the physical uniform curve metric. These conditions taken literally do not force close approach. The folded strip counterexample keeps the physical positions convergent too. Aggressive readings of the older statements would conflate this topological point with identifying a scaling law. We credit the general issue and the positive physical transfer under the crossing hypotheses to [Karrila](https://arxiv.org/abs/1810.05608v3).
* No q = 0 random-cluster assertion is made. The [below-one preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Self-dual-random-cluster-interfaces-below-one-September-23-2026/paper.pdf) explicitly separates its smooth-domain result from the original square in the introduction. Much of the below-one proof is already uniform in the geometry. The new cut in chart coordinates avoids assuming that inserted intervals have small physical diameter.

## Checks on Theorem A

1. An independent comparison theorem is possible even if the limit on uniformly approximating polygons has yet to be identified. The only bulk input is a buffered crossing estimate, e.g. [Duminil-Copin–Li–Manolescu, Theorem 1.1](https://arxiv.org/pdf/1711.02338v1). Its parameter range includes 4. There is no use of free-boundary RSW up to the sides at weight 4.
2. The relevant cost is a change in law, including the partition function. Matching the geometric routes alone would be insufficient. The monotone cluster exploration starts on the removed side and couples the unexposed exterior exactly. Free and wired cuts are made in successive laws. The second law is allowed to have a relocated opposite wire because there is no shortcut into the sectors still to be treated.
3. At an endpoint the two sides can lie arbitrarily close in physical space. Only wire attachments accessible within the graph in an annulus matter. The base in each sector can enter a vanishing chart cap only near the physical endpoint of the corresponding spoke. Tracing a path through the base outside the small ball in Lemma 4.1 is therefore impossible. This is how the proof avoids any assumption of separation between the two complete arcs.
4. At a given level the count of cuts of length at least h times 2 to the minus j is bounded by perimeter divided by length. If the mesh itself reaches the threshold, the number of lattice intersections gives the same bound. A first wide cut has a unique list of predecessors, even in a sector that folds back repeatedly. Discarding this uniqueness and summing over independent choices of the predecessors would lose the estimate.
5. The small set of coarse levels is sent to the mesh limit first. The large-index tail is bounded by a convergent geometric sum with exponent 1 − mλ/2, using disjoint conditional arm tests. The number of boundary sectors can then increase by choosing the physical tolerance slowly. The local drawing errors occur at the two coupling stages and do not add once per cut.

## Checks on the input for Theorem B

* In the below-one preprint, Lemma 10.5 supplies the local tile construction. Only its final assertion about uniform convergence on the closed disk requires the global approximation. This paper proves the needed convergence on interior compacts and convergence of the marked angles directly. Tab slots at repeated physical locations are treated as separate incidences.
* Theorem 10.8 supplies the uniform avoidable-quad estimate. Theorem 10.2 and Proposition 10.7 require bounded physical range, a basepoint disk and chart separation. They are applied first at fixed insertion length. The transfer via Lemma 4.9 is made on a cap containing a fixed interior ball. Its chart cross-ratio is computed in the half-disk, not by substituting the cross-ratio of the whole domain.
* The ODE protection and martingale computation follow Proposition 10.10 there. The pairing martingale is normalized before the law comparison, with the inserted interval fixed. Reversing this order could divide a total variation error by a vanishing probability. Removing the stops uses two probe positions. The exponent h is positive for every fixed q in the open interval.
* The published literature and the preprints are used as mathematical inputs. The two OpenAI PDFs read for this project matched the files at the pinned commit byte for byte. The SHA-256 digests are recorded below.

| Reference | Digest |
| --- | --- |
| Below unit weight | `bf15a86507a1018464d2dc7a5d8ad3c02921dc9b0275dd424ba846e87dd15210` |
| At and above unit weight | `b14b09c2088272ae1f3b135cf349f6dbf05aa81e9cb66fc629396a8ac518d10b` |

## Audit and priority

[Jardine, Finding 1](https://github.com/JJardine919/openai-math-audit#finding-1-square-lattice-fk-interfaces-critical) concerns the September manuscript for 1 ≤ q < 4. [Pei, Section 1.1](https://hexagonmath.org/2612.06859v1) discusses the parallel calculation in the [October manuscript used here](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Conformal-Limits-of-Critical-Square-Lattice-Random-Cluster-Interfaces-October-5-2026/paper.pdf). The assertion under dispute is that a power gain claimed for two differences would apply to the unmodified primitive as well. In Section 5.1 of the October paper a primitive sums over positions on a whole path. Taking a difference along a common arriving prefix leaves finitely many positions near its endpoint. The term counts therefore differ. This explains the objection to the audit. It does not verify the other steps of the reflection argument. The below-one paper is a separate input, and Jardine explicitly excludes its below-one main result from that particular objection.

Searched arXiv and Hexagon for work on random-cluster interfaces, the marked-domain hypothesis, FK crossings and boundary convergence. Compared the statements in the two releases, Karrila's work and Pei's December papers, including [connection probabilities](https://hexagonmath.org/2612.06858v1). The exact FK trimming comparison was not found there. No priority claim follows from this search.

## Finite geometry check

The standard-library script builds both grids with offset half a mesh. It independently computes connected components, the chain of mixed triangles, the signs of the distance differences on either side of each test point and equality at the test points. The change-corner pieces were separately derived, since one of the two inward bonds must be present there. The run included all configurations for N = 1,2 and deterministic samples for N = 3,6,10.

| N | Configurations | Mixed triangles |
|---|---:|---:|
| 1 | 4 | 24 |
| 2 | 256 | 3,984 |
| 3 | 66 | 1,836 |
| 6 | 66 | 5,248 |
| 10 | 66 | 12,108 |
