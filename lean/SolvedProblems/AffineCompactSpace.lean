module

public import SolvedProblems.AffineCompactRestriction
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sets.Closeds

@[expose] public section
namespace AffineCompact

variable {A : Type u} [DecidableEq A] {P : A → A → Prop}

theorem Word.restrict_surjective (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬ P a a) (S : Finset A) : ∀ {T} (h : T ⊆ S),
    Function.Surjective (fun z : Word P S => z.restrict h) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro T h w
    by_cases eq : S = T
    · subst T
      exact ⟨w, w.restrict_self⟩
    obtain ⟨a,ha,hT⟩ : ∃ a ∈ S, a ∉ T := by
      by_contra! hs
      exact eq (Finset.Subset.antisymm hs h)
    have tail : T ⊆ S.erase a := fun x hx => Finset.mem_erase.mpr ⟨fun e => hT (e ▸ hx),h hx⟩
    obtain ⟨v,hv⟩ := ih _ (Finset.erase_ssubset ha) tail w
    obtain ⟨z,hz⟩ := Word.extend_drop (P := P) tr ir ha v
    refine ⟨z, ?_⟩
    have eqv : z.restrict (Finset.erase_subset a S) = v := (z.drop_restrict a).symm.trans (Word.ext hz)
    exact (z.restrict_restrict (Finset.erase_subset a S) tail).symm.trans
      ((congrArg (fun t => t.restrict tail) eqv).trans hv)

private theorem word_nonempty (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a)
    (S : Finset A) : Nonempty (Word P S) := by
  let w : Word P ∅ := ⟨[],.nil,fun _ => by simp,.nil⟩
  obtain ⟨v,_⟩ := Word.restrict_surjective (P := P) tr ir S (Finset.empty_subset S) w
  exact ⟨v⟩

instance (S : Finset A) : TopologicalSpace (Word P S) := ⊥

instance (S : Finset A) : DiscreteTopology (Word P S) := ⟨rfl⟩

/-- A linear extension, given by its compatible induced linear orders on every
finite subset. The topology is agreement on finite restrictions. -/
def Extension (P : A → A → Prop) := {x : (S : Finset A) → Word P S //
  ∀ (S T : Finset A) (h : T ⊆ S), (x S).restrict h = x T}

instance : TopologicalSpace (Extension P) := instTopologicalSpaceSubtype

private theorem closed_all {X : Type*} [TopologicalSpace X] {I : Sort*} {p : X → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter h

private theorem closed_restriction (S T : Finset A) (h : T ⊆ S) :
    IsClosed {x : (F : Finset A) → Word P F | (x S).restrict h = x T} :=
  isClosed_eq ((continuous_of_discreteTopology (f := fun z : Word P S => z.restrict h)).comp
    (continuous_apply S)) (continuous_apply T)

instance : CompactSpace (Extension P) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact closed_all fun S => closed_all fun T =>
    closed_all fun h => closed_restriction (P := P) S T h

/-- Every finite extension occurs as the restriction of a global extension.
For finitely many coherence conditions, a word on the union of their supports
is enough. Compactness then imposes all conditions simultaneously. -/
theorem Extension.project_surjective (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬ P a a) (S : Finset A) : Function.Surjective (fun x : Extension P => x.val S) := by
  classical
  intro w
  let X := (F : Finset A) → Word P F
  let test (F : Finset A) : Set X := {x | x S = w ∧
    ∀ (I J : Finset A) (h : J ⊆ I), I ⊆ F → (x I).restrict h = x J}
  have closed (F : Finset A) : IsClosed (test F) := by
    apply IsClosed.inter (isClosed_eq (continuous_apply S) continuous_const)
    exact closed_all fun I => closed_all fun J => closed_all fun h =>
      closed_all fun _ => closed_restriction (P := P) I J h
  have finite (D : Finset (Finset A)) : (⋂ F ∈ D, test F).Nonempty := by
    let U := S ∪ D.biUnion id
    have hs : S ⊆ U := Finset.subset_union_left
    obtain ⟨v,hv⟩ := Word.restrict_surjective (P := P) tr ir U hs w
    let x (F : Finset A) := if h : F ⊆ U then v.restrict h else (word_nonempty (P := P) tr ir F).some
    refine ⟨x, Set.mem_iInter.mpr (fun F => Set.mem_iInter.mpr fun hF => ?_)⟩
    constructor
    · simpa [x,hs] using hv
    · intro I J h hi
      have big : F ⊆ U := (Finset.subset_biUnion_of_mem id hF).trans Finset.subset_union_right
      have hI := hi.trans big
      have hJ := h.trans hI
      simpa [x,hI,hJ] using v.restrict_restrict hI h
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty closed finite
  have allF := Set.mem_iInter.mp hx
  exact ⟨⟨x, fun I J h => (allF I).2 I J h (Finset.Subset.refl I)⟩, (allF S).1⟩

end AffineCompact
