import DMM.NormalPull
import DMM.TorsionResult

/-! Finite image of a hypersurface and the actual preperiodic
surface used for the upper bound on relative special dimension. -/
namespace DMM
open MvPolynomial Function
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Every factor of the pulled-back equation which vanishes at the origin
covers the whole target hypersurface. -/
theorem hypersurface_lift {φ : Four K →ₐ[K] Four K}
    (hf : φ.toRingHom.Finite) {G : (Fin 4 → K) → Fin 4 → K}
    (ev : Substitution G φ) {P D : Four K} (hp : Prime P)
    (hd : D ∣ φ P) (hz : aeval (0 : Fin 4 → K) D = 0)
    {y : Fin 4 → K} (hy : aeval y P = 0) :
    ∃ x : Fin 4 → K, aeval x D = 0 ∧ G x = y := by
  have hn : D ≠ 0 :=
    ne_zero_of_dvd_ne_zero ((map_ne_zero_iff φ (finite_injective φ hf)).mpr hp.ne_zero) hd
  obtain ⟨r,hr,hrd,_⟩ := prime_at D _ hn hz
  obtain ⟨p,hp',he⟩ := image_equation φ.toRingHom hf (finite_injective φ hf) hr
  have hdp := (he P).mpr (hrd.trans hd)
  have hc : (Ideal.span {D}).comap φ.toRingHom ≤ vanishingIdeal K {y} := by
    intro f h
    have hh := (he f).mpr (hrd.trans (Ideal.mem_span_singleton.mp h))
    obtain ⟨s,rfl⟩ := ((hp'.irreducible.associated_of_dvd hp.irreducible hdp).dvd').trans hh
    rw [mem_vanishingIdeal_singleton_iff,map_mul,hy,zero_mul]
  obtain ⟨L,hL,hM,hP⟩ := preimage_ideal hf _ _ hc
  obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  refine ⟨x,(mem_vanishingIdeal_singleton_iff _ _).mp
    (hL (Ideal.mem_span_singleton.mpr (dvd_refl D))),?_⟩
  ext i
  have e := hP ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).mpr (by simp))
  change φ (X i - C (y i)) ∈ vanishingIdeal K {x} at e
  rw [mem_vanishingIdeal_singleton_iff,ev] at e
  simpa [sub_eq_zero] using e

variable [CharZero K] {t : K}
def residualSurface (t : K) := locus (fun p => B t p = 0)

theorem quintic_to_quadric (ht : BaseFree t) (D : Four K)
    (hd : D ∣ q (indets K) * B (C t) (indets K))
    (hz : aeval (0 : Fin 4 → K) D = 0) :
    projectiveMap t ht '' locus (fun p => aeval (vector p) D = 0) = quadricSet K := by
  obtain ⟨φ,ev,hf⟩ := pull_forms (by decide : 0 < 5) (qLift_forms ht)
  change Substitution (coneMap t) φ at ev
  have e : φ (q (indets K)) = q (indets K) * B (C t) (indets K) := by
    apply MvPolynomial.funext
    intro x
    rw [← aeval_eq_eval x,ev,eval_quad,point_cone,normal,map_mul,eval_quad,eval_octic]
  rw [← e] at hd
  have vp (x : Fin 4 → K) : vector (point x) = x := by funext j; fin_cases j <;> rfl
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,he,rfl⟩,rfl⟩
    obtain ⟨w,hw⟩ := hd
    rw [vp] at he
    refine ⟨_,ht x hx,?_,rfl⟩
    change q (point (coneMap t x)) = 0
    rw [← eval_quad,← ev,hw,map_mul,he,zero_mul]
  · rintro ⟨y,hy,hq,rfl⟩
    obtain ⟨x,hx,h⟩ := hypersurface_lift hf ev (quadric_prime K) hd hz
      ((eval_quad _).trans hq)
    have xn : x ≠ 0 := by
      intro e
      apply hy
      rw [← h,e]
      simpa using (coneScale t 0 (0 : Fin 4 → K))
    refine ⟨_,⟨x,xn,by dsimp only; rw [vp,hx],rfl⟩,?_⟩
    rw [proj_apply]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1,by rw [one_smul,h]⟩

theorem quadric_onto (ht : BaseFree t) :
    projectiveMap t ht '' quadricSet K = quadricSet K := by
  have e := quintic_to_quadric ht (q (indets K)) (dvd_mul_right _ _)
    (by rw [eval_quad]; simp [point,q])
  simpa only [eval_quad,point_vector,quadricSet] using e

set_option maxHeartbeats 1800000 in
theorem residual_onto (ht : BaseFree t) :
    projectiveMap t ht '' residualSurface t = quadricSet K := by
  have e := quintic_to_quadric ht (B (C t) (indets K)) (dvd_mul_left _ _)
    (by rw [eval_octic]; simp [point,B,b0])
  simpa only [eval_octic,point_vector,residualSurface] using e

theorem curve_onto_diagonal (ht : BaseFree t) :
    projectiveMap t ht '' locus (onCurve t) = locus (K := K) onDiagonal := by
  refine Set.Subset.antisymm (Set.mapsTo_iff_image_subset.mp (projective_first ht)) ?_
  rintro _ ⟨y,hy,⟨hq,hz⟩,rfl⟩
  obtain ⟨_,⟨x,hx,hb,rfl⟩,h⟩ := (residual_onto ht).symm.subset
    (show Projectivization.mk K y hy ∈ quadricSet K from ⟨y,hy,hq,rfl⟩)
  refine ⟨_,⟨x,hx,⟨hb,?_⟩,rfl⟩,h⟩
  rw [proj_apply] at h
  obtain ⟨c,e⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
  have ec : c * (point y).z = fz (point x) := congrFun e 2
  rw [← ec,hz,mul_zero]

theorem surface_preperiodic (ht : BaseFree t) :
    locus (onCurve t) ⊆ residualSurface t ∧ residualSurface t ≠ quadricSet K ∧
    projectiveMap t ht '' residualSurface t = quadricSet K ∧
    projectiveMap t ht '' quadricSet K = quadricSet K := by
  have sub : locus (onCurve t) ⊆ residualSurface t := by
    rintro _ ⟨x,hx,h,rfl⟩
    exact ⟨x,hx,h.1,rfl⟩
  exact ⟨sub,fun h => curve_not_subset_quadric t (sub.trans h.subset),residual_onto ht,quadric_onto ht⟩
end
end DMM
