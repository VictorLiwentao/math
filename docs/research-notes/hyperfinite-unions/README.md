# Finite partitions with sparse failure times

Wentao Li and ChatGPT (OpenAI) · Research draft · December 25, 2026

[Question and scope](target.json) · [BibTeX](citation.bib)

**Partial progress on the union problem.** The argument below is a direct adaptation of the slow choice of rows in diagonal averaging. Its novelty has not been established.

Let X be a standard Borel space. Suppose E is the increasing union of hyperfinite Borel equivalence relations E_i, indexed by positive integers. Let G_1,G_2,… be an arbitrary prescribed sequence of locally finite graphs on the nonnegative integers, each with finite chromatic number.

**Proposition.** There are finite-class Borel equivalence relations P_t contained in E such that, for every finite D in a single E-class, the set

    B(D) = {t : D is not contained in a single P_t-class}

induces only finitely many edges in each G_j.

In particular one can arrange for the gaps between successive exceptional times to tend to infinity, simultaneously after each of countably many prescribed reorderings and passages to subsequences. This implies zero upper Banach density of the exceptions in each such time coordinate.

**Proof.** Adjoin E_0 equal to the diagonal. Write E_i as the increasing union over s of finite-class Borel equivalence relations R_{i,s}. Choose increasing symmetric reflexive locally finite Borel relations H_i ⊆ E_i with union E. For example, take H_i to be the union of the R_{a,b} for a,b ≤ i. Put

    L_i(x) = min{s : H_i(x) ⊆ [x]_{R_{i,s}}},
    A_0(x) = 0,
    A_i(x) = max{L_i(x), 1 + max{A_{i−1}(y) : y in H_i(x)}},
    h_s(x) = max{i : A_i(x) ≤ s}.

All functions are Borel by the enumeration theorem for countable sections. The row times A_i strictly increase. Thus h_s(x) tends to infinity and changes by at most one when s increases by one. If x E y and h_s(x)=i is large, then y lies in H_i(x), so A_{i−1}(y) < A_i(x) ≤ s. By symmetry the two heights eventually differ by at most one. This holds simultaneously for all pairs in any fixed finite D as in the proposition.

On the time indices take the graph G consisting of the infinite path and all edges {s,t} of G_j with min(s,t) ≥ j. Each vertex belongs to only finitely many relevant graphs and has finite degree in each. Thus d(t), its distance from 0, tends to infinity, and |d(t)−d(s)| ≤ 1 on every edge. Choose a finite proper coloring of each G_j. Encode the sequence of colors at t as a point θ_t in the interval [0,1/2] by a continuous injection of the product of the finite color sets, for example a concatenation of fixed-width binary blocks read as ternary digits 0 and 2, scaled by 1/2. Compactness and injectivity imply a uniform positive lower bound δ_j on |θ_s−θ_t| for every edge of G_j.

Choose the row

    k_t(x) = floor(sqrt(h_{d(t)}(x)) + θ_t).

The chosen index is at most the height and tends to infinity. Partition X by the pair consisting of k_t(x) and the R_{k_t(x),d(t)}-class of x. Equivalently x P_t y if the two indices agree and the two points are related by that finite relation. This gives finite-class Borel equivalence relations contained in E.

Fix a nonempty D and x in D. For large t, if all the indices on D agree, then D lies in a P_t-class. Indeed H_{k_t(x)}(x) contains D and the clock d(t) has passed L_{k_t(x)}(x). Along any unbounded sequence of bad times the numbers sqrt(h_{d(t)}(y)) for y in D therefore straddle a rounding boundary after adding θ_t. Their spread tends to zero, so

    dist(sqrt(h_{d(t)}(x)) + θ_t, ℤ) → 0 along B(D).

If infinitely many edges in G_j had both endpoints bad, local finiteness would give a sequence of such edges with both endpoints tending to infinity. Eventually these are edges in G. The clock values on each edge differ by at most one, hence the two square roots for x differ by a quantity tending to zero. The displayed limit forces the differences of the θ-values to tend to zero modulo one. This contradicts δ_j ≤ |θ_s−θ_t| ≤ 1/2.

For the last assertion, for each prescribed injection f of the time indices and each integer r ≥ 1 include the graph with edges {f(t),f(t+r)}. These are disjoint unions of paths. No fixed gap r can occur infinitely often among the exceptional indices in that ordering. Given any gap bound, outside a finite prefix the number of exceptional indices in an interval of length N is at most one plus N divided by the bound. Letting the bound grow yields upper Banach density zero.

**Limit.** The graphs must be prescribed before choosing the partitions. For any such countable family one can greedily construct an infinite set that contains only finitely many edges of each graph, avoiding the first n graphs at the nth choice. Thus this conclusion alone leaves room for infinitely many failures. The partitions need not be increasing. Were exceptions known to be finite, the intersections of the tails of the P_t would give a hyperfinite exhaustion.

## Context

- Su Gao and Ming Xiao, [An order analysis of hyperfinite Borel equivalence relations](https://arxiv.org/abs/2404.17516v3), 2024. The question is stated in the introduction.
- Iian B. Smythe, [Equivalence of Cohen generics is hyperfinite](https://arxiv.org/abs/2611.30679), 2026. Its conclusion is for a specific union.
- Konstantin Slutsky, [Measure-hyperfiniteness and Borel amenability of countable Borel equivalence relations](https://hexagonmath.org/2612.00062v1), 2026, Sections 3 and 4. The height scheduling is related to the diagonal averaging construction. This note selects finite partitions directly.

## Finite-depth extension

For completeness, the same argument gives a bound on the number of sparse exceptional sets for finite iteration of the union operation. Suppose a depth-r hierarchy starts with E at the root, each internal node is an increasing countable union of its children, and at depth r all equivalence relations have finite classes. Each relation is Borel. Number children by positive integers and add a zeroth child equal to the diagonal at every internal node, with only diagonal descendants. For r ≥ 1 one can achieve the preceding conclusion with the bad set covered by r−1 sets that each induce finitely many edges of every G_j.

Here are details. For each nonleaf node p choose an increasing sequence H_{p,i} of reflexive locally finite symmetric Borel relations exhausting its relation E_p, satisfying H_{p,i} ⊆ E_{p⌢i}. These exist by finite unions of the finitely many leaf relations below p with all subsequent indices at most i. For a leaf, put H_{p,i}=E_p. Let N_i be the union of H_{p,i} over all nodes p with coordinates at most i. These are increasing locally finite relations exhausting E. At time s the last coordinate along every path will be the unrounded number s. Construct the first r−1 clocks backwards from the last coordinate.

Suppose all coordinate functions c_b(x,s) have been constructed for b>a, each tending to infinity in s for fixed x. For each integer i≥1 and each node p at depth a−1 with coordinates at most i, the finite set H_{p,i}(x) lies in the class of x in the child p⌢i. Hence choose a finite threshold L_i(x) such that for every s≥L_i(x) and every such p,

    H_{p,i}(x) ⊆ H_{p⌢i,c_{a+1}(x,s)}(x).

An actual rounded coordinate will use an offset θ. To avoid any dependence on future offsets, c_b here denotes the lower endpoint floor(sqrt(h_s^b(x))) for b<r, and c_r(x,s)=s. Choose the threshold by countable search, then run the A_i recurrence with N_i and these L_i to obtain h_s^a, and set c_a to its lower endpoint. All functions are Borel.

At time t take s=d(t), choose each index a<r by rounding sqrt(h_s^a(x))+θ_t down, and the final index r to be s. Partition by the full path of indices and the class of x in the selected finite leaf. The indices on this path are nondecreasing because A_i≥L_i can be required to ensure c_{a+1}(x,s)≥i for every s≥L_i. Each index at a<r is at most h_s^a(x). The threshold conditions therefore apply successively from the root and show that the leaf class contains H_{∅,i_1}(x). This contains any fixed finite D from the E-class of x at all sufficiently late times. Thus eventually a failure on D requires a discrepancy in one of the first r−1 indices. For each such index the preceding argument gives a sparse set of discrepancies. Finite initial exceptions can be absorbed into one such set when r≥2. At r=1 the leaf exhaustion itself eventually succeeds on D, so the assertion in this case is understood modulo finitely many times.

[Research notes](../../../#other-research-notes)
