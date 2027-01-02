import DMM.TorsionLift

/-! A point above zero gives a single witness outside the quadric. -/
namespace DMM
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem outside_from_certificate (t : K)
    (cert : ∀ v : Fin 4 → K, v ≠ 0 → q (point v) = 0 → fz (point v) = 0 →
      b0 (point v) = 0 → fx (point v) = 0 → False) :
    ∃ v : Fin 4 → K, v ≠ 0 ∧ onCurve t (point v) ∧ q (point v) ≠ 0 := by
  obtain ⟨v,hv,hc,he⟩ := curve_meets_tangent t 0
  have hx : fx (point v) = 0 := by simpa [tangentLine,F] using he
  have hb : b0 (point v) = 0 := by simpa [B,hx] using hc.1
  exact ⟨v,hv,hc,fun hq => cert v hv hq hc.2 hb hx⟩

omit [IsAlgClosed K] in
lemma outside_projective {t : K} {v : Fin 4 → K} (hv : v ≠ 0)
    (hc : onCurve t (point v)) (hq : q (point v) ≠ 0) :
    ¬ locus (onCurve t) ⊆ locus (fun p => q p = 0) := by
  intro h
  obtain ⟨w,hw,he,e⟩ := h (show Projectivization.mk K v hv ∈ locus (onCurve t)
    from ⟨v,hv,hc,rfl⟩)
  obtain ⟨c,hc'⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp e.symm
  apply hq
  rw [← hc']
  have eq : q (point (c • w)) = c^2 * q (point w) := by
    simp only [q,point,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq,he,mul_zero]

end DMM
