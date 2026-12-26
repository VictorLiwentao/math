# A covering obstruction for small Dowker spaces

Wentao Li and ChatGPT (OpenAI) · Working note, December 25, 2026

The [question](https://arxiv.org/abs/2612.09821) is whether ZFC proves the existence of a normal Hausdorff Dowker space of size ℵ₁. This argument restricts potential examples in models of the Proper Forcing Axiom (PFA). It leaves the question open.

[Question and source record](target.json)

## Claim

Assume the P-ideal dichotomy (PID) and ℵ₁ < 𝔭, as under PFA. Let X be a normal Hausdorff space of cardinal ℵ₁ and countable extent (every closed discrete subspace is countable). Suppose W₁ ⊆ W₂ ⊆ … are open and cover X. Pick any open cover (Vₓ) indexed by X with x ∈ Vₓ and closure of Vₓ contained in some Wₙ depending on x.

There is a countable cover of X by sets Aᵢ and a number kᵢ for each such set with the following property. Each countable subset of Aᵢ lies in a finite union of Vₓ whose closures are contained in Wₖᵢ.

**Proof.** Let I consist of the countable subsets B of X such that B ∩ Vₓ is finite for every x. This is a P-ideal. For Bⱼ in I enumerate each infinite Bⱼ without repetition and use the empty sequence for finite Bⱼ. For each x let fₓ(j) be a cutoff past the finite intersection with Vₓ. There are at most ℵ₁ functions. Since 𝔭 ≤ 𝔟, a single function g eventually dominates all of them. The union over j of the tails beginning at g(j) meets each Vₓ in a finite set and contains each Bⱼ modulo finitely many points.

The first alternative of PID would give an uncountable set Y all of whose countable subsets belong to I. Then each Vₓ meets Y only finitely, making Y closed discrete by the T₁ property. This is excluded. The second alternative gives X = ⋃ Aᵢ where each Aᵢ meets each member of I in only finitely many points.

Fix i and an infinite countable B ⊆ Aᵢ. If B has no finite subcover by the Vₓ, the sets B ∖ Vₓ have all finite intersections infinite. Otherwise cover the finite remainder point by point. The definition of 𝔭 gives an infinite subset of B almost contained in every B ∖ Vₓ. It belongs to I, a contradiction. Finally, if the heights of the finite covers could not be uniformly bounded, choose one countable witness Bₙ for every failed height n. Their union has a finite cover of some height k, contradicting Bₖ. ∎

## Consequences

If X has countable tightness, every point in the closure of Aᵢ lies in the closure of a countable subset of Aᵢ. Thus cl(Aᵢ) ⊆ Wₖᵢ. More generally this conclusion only requires countable tightness at points outside Wₖᵢ. Taking the finite union of cl(Aᵢ) for i ≤ n with kᵢ ≤ n gives an increasing closed cover subordinate to Wₙ. To see this gives countable paracompactness, enlarge each closed set to an open subset with closure inside Wₙ by normality. The finite unions of these enlargements give increasing open sets Oₙ covering X with cl(Oₙ) ⊆ Wₙ. The sets Wₙ ∖ cl(Oₙ₋₂) form a locally finite refinement, with nonpositive indices interpreted as empty. For an arbitrary countable cover take Wₙ to be the first n sets combined and split each refinement member into finitely many pieces by intersecting with these n sets. The normal-space product criterion now rules out a Dowker space.

If X is Dowker, take Wₙ witnessing the failure. Some Aᵢ cannot even be covered by countably many closed sets each contained in some Wₙ, by the same argument. For every countable B ⊆ Aᵢ expand its finite closed cover inside Wₖᵢ to one open set containing B whose closure lies in Wₖᵢ. At each countable ordinal α choose such an expansion for the previously chosen points and take a new point of Aᵢ outside the union of all expansion closures chosen so far. The sequence of length ω₁ is free, since the closure of each initial segment and the closure of the complementary tail are separated by its expansion. The closure of Aᵢ meets every X ∖ Wₙ. Each such point for n ≥ kᵢ has uncountable tightness, as witnessed by Aᵢ itself.

Compare [Nyikos and Zdomskyy, §2](https://arxiv.org/abs/1712.03906v2), which uses PID and local compactness. Here the ideal tests a single cover. The argument gives no general exclusion of uncountable closed discrete subsets or points of uncountable tightness. No novelty claim.
