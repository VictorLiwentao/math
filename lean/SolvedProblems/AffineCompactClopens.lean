module

public import SolvedProblems.AffineCompactSpace

@[expose] public section
namespace AffineCompact
open TopologicalSpace
variable {A : Type u} [DecidableEq A] {P : A → A → Prop}

theorem Extension.continuous_project (S : Finset A) : Continuous (fun x : Extension P => x.val S) :=
  (continuous_apply S).comp continuous_subtype_val

/-- Compactness shows that every clopen event is determined by its restriction
to one finite subposet. Otherwise compactness gives two different outcomes
for two extensions agreeing on every finite set. -/
theorem Extension.clopen_finite (C : Clopens (Extension P)) :
    ∃ (S : Finset A) (E : Set (Word P S)), ∀ x : Extension P, x ∈ C ↔ x.val S ∈ E := by
  classical
  have good : ∃ S : Finset A, ∀ x y : Extension P, x ∈ C → y ∉ C → x.val S ≠ y.val S := by
    by_contra! bad
    let K (S : Finset A) : Set (Extension P × Extension P) :=
      {p | (p.1 ∈ C ∧ p.2 ∉ C) ∧ p.1.val S = p.2.val S}
    have closed (S : Finset A) : IsClosed (K S) :=
      ((C.isClosed.preimage continuous_fst).inter (C.isOpen.isClosed_compl.preimage continuous_snd)).inter
        (isClosed_eq ((continuous_project S).comp continuous_fst) ((continuous_project S).comp continuous_snd))
    have finite (D : Finset (Finset A)) : (⋂ S ∈ D, K S).Nonempty := by
      let T := D.biUnion id
      obtain ⟨x,y,hx,hy,eq⟩ := bad T
      refine ⟨(x,y), Set.mem_iInter.mpr (fun S => Set.mem_iInter.mpr fun hS => ?_)⟩
      have incl : S ⊆ T := Finset.subset_biUnion_of_mem id hS
      exact ⟨⟨hx,hy⟩, (x.property T S incl).symm.trans
        ((congrArg (fun v => v.restrict incl) eq).trans (y.property T S incl))⟩
    obtain ⟨⟨x,y⟩,hp⟩ := CompactSpace.iInter_nonempty closed finite
    have both := Set.mem_iInter.mp hp ∅
    have eq : x = y := Subtype.ext (funext (fun S => (Set.mem_iInter.mp hp S).2))
    exact both.1.2 (eq ▸ both.1.1)
  obtain ⟨S,hs⟩ := good
  refine ⟨S, {w | ∃ x : Extension P, x ∈ C ∧ x.val S = w}, fun x => ⟨fun hx => ⟨x,hx,rfl⟩, ?_⟩⟩
  rintro ⟨y,hy,he⟩
  exact Classical.byContradiction (fun hx => hs y x hy hx he)

noncomputable def finite_mass {X : Type*} [Fintype X] (v : X → ℤ) (E : Set X) : ℤ := by
  classical
  exact ∑ x, if x ∈ E then v x else 0

private theorem finite_mass_push {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y)
    (v : X → ℤ) (E : Set Y) : finite_mass (marginal f v) E = finite_mass v (f ⁻¹' E) := by
  classical
  unfold finite_mass marginal
  calc
    _ = ∑ y, ∑ x, if f x = y then (if y ∈ E then v x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : y ∈ E <;> simp [h]
    _ = ∑ x, ∑ y, if f x = y then (if y ∈ E then v x else 0) else 0 := Finset.sum_comm
    _ = _ := by simp

/-- The value assigned to a clopen by any finite cylinder presentation is
independent of the presentation. -/
theorem clopen_charge_of_weights (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a)
    (c : (S : Finset A) → Word P S → ℤ)
    (mass : ∀ S, ∑ w, c S w = 1)
    (restriction : ∀ {S T : Finset A} (h : T ⊆ S) w,
      marginal (fun z => z.restrict h) (c S) w = c T w) :
    ∃ μ : Clopens (Extension P) → ℤ, μ ⊤ = 1 ∧ μ ⊥ = 0 ∧
      (∀ C D, Disjoint C D → μ (C ⊔ D) = μ C + μ D) ∧
      ∀ (C : Clopens (Extension P)) (S : Finset A) (E : Set (Word P S)),
        (∀ x : Extension P, x ∈ C ↔ x.val S ∈ E) → μ C = finite_mass (c S) E := by
  classical
  choose supp ev rep using Extension.clopen_finite (P := P)
  let μ (C : Clopens (Extension P)) := finite_mass (c (supp C)) (ev C)
  have refine_to {S U : Finset A} (h : S ⊆ U) (E : Set (Word P S)) :
      finite_mass (c S) E = finite_mass (c U) ((fun z => z.restrict h) ⁻¹' E) := by
    rw [← funext (restriction h),finite_mass_push]
  have spec (C : Clopens (Extension P)) (S : Finset A) (E : Set (Word P S))
      (hE : ∀ x : Extension P, x ∈ C ↔ x.val S ∈ E) : μ C = finite_mass (c S) E := by
    let U := supp C ∪ S
    have L : supp C ⊆ U := Finset.subset_union_left
    have R : S ⊆ U := Finset.subset_union_right
    change finite_mass (c (supp C)) (ev C) = _
    rw [refine_to L,refine_to R]
    congr 1
    ext w
    obtain ⟨x,rfl⟩ := Extension.project_surjective (P := P) tr ir U w
    simpa only [Set.mem_preimage,x.property] using (rep C x).symm.trans (hE x)
  refine ⟨μ, ?_, ?_, ?_, spec⟩
  · simpa [finite_mass] using (spec ⊤ ∅ Set.univ (fun _ => Iff.rfl)).trans (by simpa [finite_mass] using mass ∅)
  · simpa [finite_mass] using spec ⊥ ∅ ∅ (fun _ => Iff.rfl)
  · intro C D disj
    let U := supp C ∪ supp D
    let E : Set (Word P U) := (fun z => z.restrict (show supp C ⊆ U from Finset.subset_union_left)) ⁻¹' ev C
    let F : Set (Word P U) := (fun z => z.restrict (show supp D ⊆ U from Finset.subset_union_right)) ⁻¹' ev D
    have hE (x : Extension P) : x ∈ C ↔ x.val U ∈ E := by simpa only [E,Set.mem_preimage,x.property] using rep C x
    have hF (x : Extension P) : x ∈ D ↔ x.val U ∈ F := by simpa only [F,Set.mem_preimage,x.property] using rep D x
    have hU (x : Extension P) : x ∈ C ⊔ D ↔ x.val U ∈ E ∪ F := (hE x).or (hF x)
    rw [spec _ _ _ hU, spec _ _ _ hE, spec _ _ _ hF]
    unfold finite_mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    obtain ⟨x,rfl⟩ := Extension.project_surjective (P := P) tr ir U w
    by_cases he : x.val U ∈ E
    · have hf : x.val U ∉ F := fun hh =>
        (Set.disjoint_left.mp (Clopens.coe_disjoint.mpr disj)) ((hE x).mpr he) ((hF x).mpr hh)
      simp [he,hf]
    · simp [he]
end AffineCompact
