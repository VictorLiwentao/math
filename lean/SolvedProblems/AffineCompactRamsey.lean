module

public import SolvedProblems.AffineCompactOrbit
public import SolvedProblems.AffineCompactInstance

@[expose] public section
namespace AffineCompact
variable {A : Type u} [LinearOrder A] {P : A → A → Prop} {V : Type v} [MulAction (Aut P) V]

/-- The embedding Ramsey property of the homogeneous expanded structure.
Any finite coloring of embeddings of S admits a copy of T on which all
expanded embeddings of S have the same color. On a homogeneous structure
finite embeddings are restrictions of expansion-preserving automorphisms. -/
def RamseyExpansion (L : Extension P) : Prop :=
  ∀ (S T : Finset A) (n : ℕ) (color : (S → A) → Fin n),
    ∃ k : Aut P, k.pull L = L ∧
      ∀ (g h : Aut P), g.pull L = L → h.pull L = L →
        (∀ a : S, g.ord a ∈ T) → (∀ a : S, h.ord a ∈ T) →
        color (fun a => k.ord (g.ord a)) = color (fun a => k.ord (h.ord a))

private theorem finite_fixed {L : Extension P} (ramsey : RamseyExpansion L)
    (smooth : Smooth P V) {B : Type*} [Fintype B] (f : V → B)
    (D : Finset ({g : Aut P // g.pull L = L} × V)) :
    ∃ k : Aut P, ∀ d ∈ D, f (k • (d.1.val • d.2)) = f (k • d.2) := by
  classical
  choose supp hs using smooth
  let U := D.image Prod.snd
  let S := U.biUnion supp
  let T := S ∪ D.biUnion (fun d => d.1.val.image S)
  let restrict (g : Aut P) (a : S) : A := g.ord a.val
  let palette := Fintype.equivFin (U → B)
  let color (a : S → A) := if h : ∃ g, restrict g = a then palette (fun v : U => f (h.choose • v.val))
    else palette (fun v : U => f v.val)
  have col (g : Aut P) : color (restrict g) = palette (fun v : U => f (g • v.val)) := by
    have hg : ∃ k, restrict k = restrict g := ⟨g,rfl⟩
    simp only [color,dite_eq_left hg]
    apply congrArg palette
    funext v
    have sv : supp v.val ⊆ S := Finset.subset_biUnion_of_mem supp v.property
    have eq : (g⁻¹*hg.choose) • v.val = v.val := hs _ _ (fun a ha => by
      have fix : hg.choose.ord a = g.ord a := congrFun hg.choose_spec ⟨a,sv ha⟩
      simp [fix])
    have moved : hg.choose • v.val = g • v.val := by
      calc _ = g • ((g⁻¹*hg.choose) • v.val) := by simp [mul_smul]
           _ = _ := congrArg _ eq
    exact congrArg f moved
  obtain ⟨k,_,mono⟩ := ramsey S T _ color
  refine ⟨k,fun d hd => ?_⟩
  have hId (a : S) : (1 : Aut P).ord a ∈ T := Finset.mem_union_left _ a.property
  have hh (a : S) : d.1.val.ord a ∈ T := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨d,hd,Finset.mem_map_of_mem _ a.property⟩)
  have result := mono d.1.val 1 d.1.property (Aut.pull_one L) hh hId
  change color (restrict (k*d.1.val)) = color (restrict k) at result
  rw [col,col] at result
  have val := congrFun (palette.injective result) (⟨d.2,Finset.mem_image_of_mem _ hd⟩ : U)
  simpa only [mul_smul] using val

/-- The Ramsey property supplies a solution invariant under every automorphism
preserving the distinguished order. Compactness combines all finite sets of
requested fixed-point equalities. -/
theorem RamseyExpansion.fixed_solution {L : Extension P} (ramsey : RamseyExpansion L)
    (smooth : Smooth P V) {C B : Type*} [Fintype B] (I : Instance C V B)
    (invariant : I.Invariant (Aut P)) (fsat : I.FinSat) :
    ∃ f : V → B, I.solves f ∧ ∀ k : Aut P, k.pull L = L → ∀ v, f (k • v) = f v := by
  classical
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  let H := {g : Aut P // g.pull L = L}
  let E (d : H × V) : Set (V → B) := {s | s (d.1.val • d.2) = s d.2}
  have closed (d : H × V) : IsClosed (E d) := isClosed_eq (continuous_apply _) (continuous_apply _)
  obtain ⟨f,hf⟩ := I.ground_solution fsat
  have finite (D : Finset (H × V)) : ({s : V → B | I.solves s} ∩ ⋂ d ∈ D, E d).Nonempty := by
    obtain ⟨k,hk⟩ := finite_fixed ramsey smooth f D
    exact ⟨fun v => f (k • v),invariant k f hf, Set.mem_iInter.mpr (fun d => Set.mem_iInter.mpr (hk d))⟩
  obtain ⟨s,sol,eq⟩ := I.closed_solutions.isCompact.inter_iInter_nonempty E closed finite
  exact ⟨s,sol,fun k hk v => Set.mem_iInter.mp eq (⟨k,hk⟩,v)⟩

end AffineCompact
