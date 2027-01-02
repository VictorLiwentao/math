import DMM.EllipticDiagonal

/-! The fibres of η consist precisely of the independent sign choices
of the two elliptic points. In particular η is finite-to-one. -/
namespace DMM.CM
open Set

lemma xPair_det {P Q : EP ℂ}
    (h : (xPair P).1 * (xPair Q).2 = (xPair P).2 * (xPair Q).1) :
    P = Q ∨ P = -Q := by
  cases P <;> cases Q
  · exact Or.inl rfl
  · simp [xPair] at h
  · simp [xPair] at h
  · apply WeierstrassCurve.Affine.Point.X_eq_iff.mp
    simpa [xPair] using h

lemma seg_dets (p q r s : ℂ × ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (c : ℂ)
    (h : c • pairSeg r s = pairSeg p q) :
    p.1*r.2 = p.2*r.1 ∧ q.1*s.2 = q.2*s.1 := by
  have h₀ : c * (2*r.1*s.1) = 2*p.1*q.1 := congrFun h 0
  have h₁ : c * (r.1*s.2+r.2*s.1) = p.1*q.2+p.2*q.1 := congrFun h 1
  have h₂ : c * (-Complex.I*(r.1*s.2-r.2*s.1)) =
      -Complex.I*(p.1*q.2-p.2*q.1) := congrFun h 2
  have h₃ : c * (2*r.2*s.2) = 2*p.2*q.2 := congrFun h 3
  rw [mul_left_comm] at h₂
  have d := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h₂
  constructor
  · by_cases hq₁ : q.1 = 0
    · have ne : q.2 ≠ 0 := fun e => hq (Prod.ext hq₁ e)
      apply mul_right_cancel₀ ne
      linear_combination -r.2*h₁/2-r.2*d/2+r.1*h₃/2
    · apply mul_right_cancel₀ hq₁
      linear_combination -r.2*h₀/2+r.1*h₁/2-r.1*d/2
  · by_cases hp₁ : p.1 = 0
    · have ne : p.2 ≠ 0 := fun e => hp (Prod.ext hp₁ e)
      apply mul_right_cancel₀ ne
      linear_combination -s.2*h₁/2+s.2*d/2+s.1*h₃/2
    · apply mul_right_cancel₀ hp₁
      linear_combination -s.2*h₀/2+s.1*h₁/2+s.1*d/2

theorem eta_eq (z w : EP ℂ × EP ℂ) :
    eta z = eta w ↔ (z.1 = w.1 ∨ z.1 = -w.1) ∧ (z.2 = w.2 ∨ z.2 = -w.2) := by
  unfold eta
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨e₁,e₂⟩ := seg_dets _ _ _ _ (xPair_ne _) (xPair_ne _) c h
    exact ⟨xPair_det e₁,xPair_det e₂⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨a,_,ha⟩ := (xPair_fibres _ _).mpr h₁
    obtain ⟨b,_,hb⟩ := (xPair_fibres _ _).mpr h₂
    exact ⟨a*b,by rw [ha,hb,pairSeg_smul]⟩

lemma eta_fibre_eq (w : EP ℂ × EP ℂ) :
    {z | eta z = eta w} = ({w.1,-w.1} : Set (EP ℂ)) ×ˢ {w.2,-w.2} := by
  ext z
  simp only [mem_ofPred_eq,eta_eq,mem_prod,mem_insert_iff,mem_singleton_iff]

theorem eta_fibre_finite (p : P3 ℂ) : {z | eta z = p}.Finite := by
  by_cases hp : p ∈ range eta
  · obtain ⟨w,rfl⟩ := hp
    rw [eta_fibre_eq]
    exact ((finite_singleton _).insert _).prod ((finite_singleton _).insert _)
  · exact finite_empty.subset (fun z hz => (hp ⟨z,hz⟩).elim)

theorem eta_fibre_bound (p : P3 ℂ) : {z | eta z = p}.ncard ≤ 4 := by
  by_cases hp : p ∈ range eta
  · obtain ⟨w,rfl⟩ := hp
    rw [eta_fibre_eq,ncard_prod]
    have e (P : EP ℂ) : ({P,-P} : Set (EP ℂ)).ncard ≤ 2 := by
      simpa using ncard_insert_le P ({-P} : Set (EP ℂ))
    exact Nat.mul_le_mul (e w.1) (e w.2)
  · have h : {z | eta z = p} = ∅ := eq_empty_of_forall_notMem (fun z hz => hp ⟨z,hz⟩)
    rw [h,ncard_empty]
    decide
end DMM.CM
