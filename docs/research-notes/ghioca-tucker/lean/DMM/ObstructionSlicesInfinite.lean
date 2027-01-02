import DMM.ObstructionSlicesInput
import DMM.ObstructionSectionDegree

/-! The normal curve is infinite. Otherwise a hyperplane could avoid all its
images in projective space. Three forms in four variables, applied to the
quadric, octic and hyperplane, give an immediate contradiction. -/
namespace DMM.CM
open Set MvPolynomial
noncomputable section

lemma normal_infinite (t : ℂ) : (normalCurve t).Infinite := by
  intro h
  let R (z : Toroid) := (eta z).rep
  have nz : (0 : Fin 4 → ℂ) ∉ R '' normalCurve t := by
    rintro ⟨z,_,e⟩
    exact (eta z).rep_nonzero e
  obtain ⟨c,hc⟩ := avoid_vectors _ (h.image _) nz
  let L : Four ℂ := ∑ i, C (c i) * X i
  have val (x : Fin 4 → ℂ) : aeval x L = planeValue c x := by
    simp [L,planeValue]
  have h₁ : aeval (0 : Fin 4 → ℂ) (q (indets ℂ)) = 0 := by
    rw [eval_quad]
    simp [q,point]
  have h₂ : aeval (0 : Fin 4 → ℂ) (B (C t) (indets ℂ)) = 0 := by
    rw [eval_octic]
    simp [B,b0,point]
  have h₃ : aeval (0 : Fin 4 → ℂ) L = 0 := by rw [val]; simp [planeValue]
  obtain ⟨v,hv,hq,hb,hl⟩ := three_polys _ _ _ h₁ h₂ h₃
  rw [eval_quad] at hq
  rw [eval_octic] at hb
  rw [val] at hl
  have hit : Projectivization.mk ℂ v hv ∈ Set.range eta := by
    rw [eta_range]
    exact ⟨v,hv,hq,rfl⟩
  obtain ⟨z,hz⟩ := hit
  have mem : z ∈ normalCurve t := (projective_octic_zero t hv hz.symm).mp hb
  exact hc _ (mem_image_of_mem R mem) ((inPlane_lift c hv hz.symm).mp hl)

lemma normal_proper (t : ℂ) : normalCurve t ≠ univ := by
  intro h
  obtain ⟨y,hy⟩ := (normal_sections t).1
  rw [h] at hy
  have e : {x : EP ℂ | (x,y) ∈ (univ : Set Toroid)} = univ := by ext; simp
  rw [e] at hy
  apply infinite_range_of_injective xLift_inj
  exact (finite_of_ncard_ne_zero (s := @univ (EP ℂ)) (by rw [hy]; decide)).subset
    (subset_univ _)

lemma octic_semi (t : ℂ) : SemiInvariant (B (C t) (indets ℂ)) := by
  intro c hc
  refine ⟨C (c^8), (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc)).map _, ?_⟩
  apply MvPolynomial.funext
  intro x
  rw [← aeval_eq_eval x,scalePoly_eval,map_mul,aeval_C,eval_octic,eval_octic]
  exact octic_homogeneous t c (point x)

lemma eta_equation_proper (r : Four ℂ) (hn : ¬ q (indets ℂ) ∣ r)
    (hr : SemiInvariant r) : {z | projectiveVanishing r (eta z)} ≠ univ := by
  intro h
  apply hn
  apply (quadric_dvd r).mpr
  intro v hv hq
  have hit : Projectivization.mk ℂ v hv ∈ Set.range eta := by
    rw [eta_range]
    exact ⟨v,hv,hq,rfl⟩
  obtain ⟨z,hz⟩ := hit
  apply (projective_lift_zero hr hv hz.symm).mpr
  exact show z ∈ {x | projectiveVanishing r (eta x)} by rw [h]; exact mem_univ _
end
end DMM.CM
