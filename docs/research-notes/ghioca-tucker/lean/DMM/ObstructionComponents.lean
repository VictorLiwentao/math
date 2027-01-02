import DMM.ObstructionDominance

/-! Noetherian extraction of the surface correspondence. We do not
identify the ordinary and Zariski product topologies. Closed algebraic
subsets of the incidence variety form a separate family. -/
namespace DMM
noncomputable section
open Set Function

variable {X : Type*}

def Indivisible (F : Set (Set X)) (V : Set X) : Prop :=
  ∀ U ∈ F, ∀ R ∈ F, V ⊆ U ∪ R → V ⊆ U ∨ V ⊆ R

structure ClosedFamily (F : Set (Set X)) : Prop where
  empty : ∅ ∈ F
  inter : ∀ U ∈ F, ∀ V ∈ F, U ∩ V ∈ F
  union : ∀ U ∈ F, ∀ V ∈ F, U ∪ V ∈ F
  dcc : WellFounded (fun x y : F => x.val ⊂ y.val)

variable {F : Set (Set X)}

lemma union_closed (D : ClosedFamily F) {C : Set (Set X)} (hc : C.Finite)
    (sub : C ⊆ F) : ⋃₀ C ∈ F := by
  induction C,hc using Set.Finite.induction_on with
  | empty => simpa using D.empty
  | @insert a s _ hs ih =>
    rw [sUnion_insert]
    exact D.union a (sub (mem_insert a s)) _ (ih (insert_subset_iff.mp sub).2)

lemma into_component (D : ClosedFamily F) {C : Set (Set X)} (hc : C.Finite)
    (sub : C ⊆ F) {V : Set X} (irr : Indivisible F V) (hn : V.Nonempty)
    (h : V ⊆ ⋃₀ C) : ∃ c ∈ C, V ⊆ c := by
  induction C,hc using Set.Finite.induction_on with
  | empty => exact (hn.ne_empty (by simpa using h)).elim
  | @insert a s _ hs ih =>
    rw [sUnion_insert] at h
    obtain ⟨ha,hsub⟩ := insert_subset_iff.mp sub
    rcases irr a ha _ (union_closed D hs hsub) h with he|he
    · exact ⟨a,mem_insert _ _,he⟩
    · obtain ⟨c,hc,e⟩ := ih hsub he
      exact ⟨c,mem_insert_of_mem _ hc,e⟩

theorem finite_decomposition (D : ClosedFamily F) {S : Set X} (hS : S ∈ F) :
    ∃ C : Set (Set X), C.Finite ∧ C ⊆ F ∧ (∀ c ∈ C, Indivisible F c) ∧ ⋃₀ C = S := by
  classical
  let P (z : F) := ∃ C : Set (Set X), C.Finite ∧ C ⊆ F ∧ (∀ c ∈ C, Indivisible F c) ∧
    ⋃₀ C = z.val
  suffices ∀ z : F, P z from this ⟨S,hS⟩
  intro z
  apply D.dcc.induction z
  rintro ⟨v,hv⟩ ih
  by_cases irr : Indivisible F v
  · exact ⟨{v},finite_singleton _,singleton_subset_iff.mpr hv,by simpa using irr,sUnion_singleton v⟩
  unfold Indivisible at irr
  push Not at irr
  obtain ⟨a,ha,b,hb,sub,na,nb⟩ := irr
  obtain ⟨U,fu,su,iu,eu⟩ := ih ⟨v ∩ a,D.inter _ hv _ ha⟩
    ⟨inter_subset_left,fun e => na (e.trans inter_subset_right)⟩
  obtain ⟨R,fr,sr,ir,er⟩ := ih ⟨v ∩ b,D.inter _ hv _ hb⟩
    ⟨inter_subset_left,fun e => nb (e.trans inter_subset_right)⟩
  refine ⟨U ∪ R,fu.union fr,union_subset su sr,
    fun c hc => hc.elim (iu c) (ir c),?_⟩
  rw [sUnion_union,eu,er]
  exact (inter_union_distrib_left v a b).symm.trans (inter_eq_self_of_subset_left sub)

lemma irreducible_image {R : X → X}
    (pull : ∀ U ∈ F, ∀ W ∈ F, U ∩ R ⁻¹' W ∈ F)
    {V : Set X} (hv : V ∈ F) (irr : Indivisible F V) : Indivisible F (R '' V) := by
  intro U hu W hw sub
  have h : V ⊆ (V ∩ R ⁻¹' U) ∪ (V ∩ R ⁻¹' W) := by
    intro x hx
    rcases sub (mem_image_of_mem _ hx) with a|a
    · exact Or.inl ⟨hx,a⟩
    · exact Or.inr ⟨hx,a⟩
  rcases irr _ (pull _ hv _ hu) _ (pull _ hv _ hw) h with e|e
  · exact Or.inl (image_subset_iff.mpr (e.trans inter_subset_right))
  · exact Or.inr (image_subset_iff.mpr (e.trans inter_subset_right))

end
end DMM
