import DMM.RelativeDimension

/-! A Ghioca--Tucker witness with a global homogeneous presentation.
The ambient closed set can be reducible. Commutation is only required
on that set, and both invariance requirements are image equalities. -/
namespace DMM.Relative
open Set Function MvPolynomial Specialize
noncomputable section
variable {K : Type*} [Field K] {t : K}

def Special (ht : BaseFree t) (V : Set (P3 K)) : Prop :=
  ∃ Y : Set (P3 K), ClosedByForms Y ∧ V ⊆ Y ∧
    ∃ (g : P3 K → P3 K) (G : ProjectiveLift g) (l n a b : ℕ),
      1 < l ∧ PresentedByForms G l ∧ 0 < n ∧ a < b ∧
      (projectiveMap t ht)^[n] '' Y = Y ∧ g '' Y = Y ∧
      (∀ y ∈ Y, (projectiveMap t ht)^[n] (g y) = g ((projectiveMap t ht)^[n] y)) ∧
      g^[a] '' V = g^[b] '' V

/-- The candidate relative dimensions on the geometric generic fiber. -/
def specialDimensions (ht : BaseFree t) : Set ℕ :=
  {d | ∃ V : Set (P3 K), locus (onCurve t) ⊆ V ∧ IntegralOfDimension V d ∧ Special ht V}

theorem nonspecial (e : K ≃+* ℂ) (ht : BaseFree t)
    (H : ∀ {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {l a b n : ℕ},
      1 < l → PresentedByForms G l → a < b → 0 < n →
      Function.Commute ((projectiveMap (e t) (Transport.baseFree e ht))^[n]) g →
      g^[a] '' locus (onCurve (e t)) ≠ g^[b] '' locus (onCurve (e t))) :
    ¬ Special ht (locus (onCurve t)) := by
  rintro ⟨Y,closed,sub,g,G,l,n,a,b,hl,hG,hn,lt,inv,_,comm,hit⟩
  have all := Transport.full_periodic_support e ht hn Y closed inv sub
  refine Transport.no_collision e ht H hl hG lt hn ?_ hit
  exact fun y => comm y (by rw [all]; exact mem_univ _)

variable [CharZero K] [IsAlgClosed K]

/-- For the witness g=f with ambient space all of P³, the required
surjectivity follows by lying over for the finite cone substitution. -/
lemma ambient_onto (ht : BaseFree t) : projectiveMap t ht '' univ = univ := by
  obtain ⟨φ,ev,hf⟩ := pull_forms (by decide : 0 < 5) (qLift_forms ht)
  change Substitution (coneMap t) φ at ev
  apply eq_univ_of_univ_subset
  intro p _
  let y := p.rep
  have hy : y ≠ 0 := p.rep_nonzero
  have inc : (⊥ : Ideal (Four K)).comap φ.toRingHom ≤ vanishingIdeal K {y} := by
    intro h hh
    have hz : φ h = 0 := (Ideal.mem_bot.mp (Ideal.mem_comap.mp hh))
    rw [(finite_injective φ hf) (hz.trans (map_zero _).symm)]
    exact Ideal.zero_mem _
  obtain ⟨L,_,hm,hp⟩ := preimage_ideal hf _ _ inc
  obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
  have he : coneMap t x = y := by
    funext i
    have h := hp ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).mpr (by simp))
    change φ (X i - C (y i)) ∈ vanishingIdeal K {x} at h
    rw [mem_vanishingIdeal_singleton_iff,ev] at h
    simpa [sub_eq_zero] using h
  have hx : x ≠ 0 := by
    intro h
    apply hy
    rw [← he,h]
    simpa using (coneScale t 0 (0 : Fin 4 → K))
  refine ⟨Projectivization.mk K x hx,mem_univ _,?_⟩
  rw [proj_apply]
  exact ((Projectivization.mk_eq_mk_iff' K _ y _ hy).mpr ⟨1,by rw [one_smul,he]⟩).trans p.mk_rep

theorem surface_special (ht : BaseFree t) : Special ht (residualSurface t) := by
  have closed : ClosedByForms (univ : Set (P3 K)) := by
    intro x hx bad
    exact (bad (mem_univ _)).elim
  refine ⟨univ,closed,subset_univ _,projectiveMap t ht,qLift ht,5,1,1,2,
    by decide,qLift_forms ht,by decide,by decide,?_,ambient_onto ht,?_,?_⟩
  · rw [iterate_one,ambient_onto]
  · intro y _
    rfl
  · change projectiveMap t ht '' residualSurface t =
      (projectiveMap t ht ∘ projectiveMap t ht) '' residualSurface t
    rw [image_comp,residual_onto ht,quadric_onto ht]

theorem surface_witness (ht : RegularFiber t) : 2 ∈ specialDimensions ht.free :=
  ⟨residualSurface t,(surface_preperiodic ht.free).1,surface_dimension ht,surface_special ht.free⟩
end
end DMM.Relative
