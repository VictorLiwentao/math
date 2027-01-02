import DMM.AnalyticModuliSpectrum
import DMM.AnalyticModuliRatio

/-! Variation in moduli for the given family of complex projective maps.
Here conjugacy is by an arbitrary invertible complex linear change of
homogeneous coordinates, and equality is imposed on projective points. -/
noncomputable section
namespace DMM
open Function Set

def ProjectivelyConjugate (s t : ℂ) : Prop :=
  ∃ (hs : BaseFree s) (ht : BaseFree t) (A : ConeTransform),
    Semiconj (Projectivization.map A.toLinearMap A.injective)
      (projectiveMap t ht) (projectiveMap s hs)

/-- Normalize a lift of the conjugating projective transformation. -/
theorem exact_of_projective {s t : ℂ} (h : ProjectivelyConjugate s t) :
    ∃ A : ConeTransform, ExactConjugacy s t A := by
  obtain ⟨hs,ht,A,hA⟩ := h
  let f (v : ConeSpace) := coneMap s (A v)
  let g (v : ConeSpace) := A (coneMap t v)
  have dA : Differentiable ℂ A := A.toLinearMap.toContinuousLinearMap.differentiable
  have df : Differentiable ℂ f := (cone_differentiable s).comp dA
  have dg : Differentiable ℂ g := dA.comp (cone_differentiable t)
  have gn : ∀ v, v ≠ 0 → g v ≠ 0 := fun v hv => A.map_ne_zero_iff.mpr (ht v hv)
  have e : ∀ v, v ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ f v = c • g v := by
    intro v hv
    have E := (hA (Projectivization.mk ℂ v hv)).symm
    rw [proj_apply,Projectivization.map_mk,Projectivization.map_mk,proj_apply] at E
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp E
    exact ⟨c,c.ne_zero,hc.symm⟩
  have sf : ∀ (a : ℂ) v, f (a • v) = a ^ 5 • f v := by
    intro a v
    unfold f
    rw [map_smul,coneScale]
  have sg : ∀ (a : ℂ) v, g (a • v) = a ^ 5 • g v := by
    intro a v
    unfold g
    rw [coneScale,map_smul]
  obtain ⟨c,hc,he⟩ := constant_ratio (by decide : 0 < 5) df dg gn e sf sg
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := 4) (by decide)
  have hn : a ≠ 0 := by
    intro hz
    exact inv_ne_zero hc (ha.symm.trans (by rw [hz]; norm_num))
  refine ⟨A.trans (LinearEquiv.smulOfUnit (Units.mk0 a hn)),fun v => ?_⟩
  change coneMap s (a • A v) = a • g v
  rw [coneScale]
  change a ^ 5 • f v = a • g v
  rw [he,smul_smul,show a^5*c = a by
    rw [pow_succ',ha,mul_assoc,inv_mul_cancel₀ hc,mul_one]]

/-- No projective conjugacy class occurs at infinitely many parameters. -/
theorem finite_projective_conjugacy (s : ℂ) :
    {t : ℂ | ProjectivelyConjugate s t}.Finite := by
  by_cases hs : BaseFree s
  · exact (finite_exact_conjugacy hs).subset (fun _ h => exact_of_projective h)
  apply Set.finite_empty.subset
  rintro t ⟨hb,_⟩
  exact (hs hb).elim

/-- Even after removing finitely many parameters, there cannot be a finite
list of conjugacy classes representing the remaining family. -/
theorem varying_moduli (S : Set ℂ) (hS : S.Finite) :
    {t : ℂ | ¬ BaseFree t ∨ ∃ s ∈ S, ProjectivelyConjugate s t}.Finite := by
  apply ((finite_base_locus_parameters ℂ).union (hS.biUnion
    (t := fun s => {t | ProjectivelyConjugate s t}) (fun s _ => finite_projective_conjugacy s))).subset
  rintro t (h|⟨s,hs,h⟩)
  · exact Or.inl h
  · exact Or.inr (mem_iUnion₂.mpr ⟨s,hs,h⟩)

end DMM
