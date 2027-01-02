import DMM.ObstructionSlicesGeometry
import DMM.ObstructionPeriods

/-! The two sign involutions of the elliptic cover preserve the normal
curve. Each period thus gives two axial periods by subtraction and
addition. Their orders divide 16 by the two explicit finite sections.
The same sections exhibit a point fixed by each involution. -/
noncomputable section
namespace DMM.CM
open Set Function WeierstrassCurve.Affine

lemma normal_flip (t : ℂ) (x y : EP ℂ) :
    (x,y) ∈ normalCurve t ↔ (-x,y) ∈ normalCurve t := by
  have e : eta (-x,y) = eta (x,y) := (eta_eq _ _).mpr ⟨Or.inr rfl,Or.inl rfl⟩
  change octicVanishing t (eta (x,y)) ↔ octicVanishing t (eta (-x,y))
  rw [e]

lemma normal_period_flip {t : ℂ} {x y : EP ℂ} (h : (x,y) ∈ periods (normalCurve t)) :
    (-x,y) ∈ periods (normalCurve t) := by
  rintro ⟨a,b⟩
  rw [Prod.mk_add_mk,normal_flip t a b,normal_flip t (a + -x) (b+y),neg_add,neg_neg]
  exact h (-a,b)

lemma normal_period_killed {t : ℂ} {x y : EP ℂ} (h : (x,y) ∈ periods (normalCurve t)) :
    (32:ℕ) • x = 0 ∧ (32:ℕ) • y = 0 := by
  have u := period_sub h (normal_period_flip h)
  have v := period_add h (normal_period_flip h)
  rw [Prod.mk_sub_mk,sub_neg_eq_add,sub_self,← two_nsmul] at u
  rw [Prod.mk_add_mk,add_neg_cancel,← two_nsmul] at v
  rw [show (32:ℕ) = 16*2 by decide,mul_smul,mul_smul]
  exact ⟨kill_horizontal (normal_sections t) u,kill_vertical (normal_sections t) v⟩

lemma finite_two_torsion : {x : EP ℂ | (2:ℕ) • x = 0}.Finite := by
  let S : Set ℂ := {0,1,-1}
  have hs : S.Finite := by simp [S]
  apply ((xPair_bound S hs).1.insert 0).subset
  intro P hP
  have he : P = -P := by
    change (2:ℕ) • P = 0 at hP
    rw [two_nsmul] at hP
    exact eq_neg_of_add_eq_zero_left hP
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    refine Or.inr ⟨x,?_,rfl⟩
    have e := (Point.some.inj he).2
    rw [negY_E] at e
    have hy : y = 0 := by linear_combination e/2
    have z : x * ((x-1) * (x+1)) = 0 := by
      rw [show x * ((x-1) * (x+1)) = x^3-x by ring,← (eqn _ _).mp h,hy]
      norm_num
    simpa [S,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] using z

lemma finite_two_power_torsion (n : ℕ) : {x : EP ℂ | (2:ℕ)^n • x = 0}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A := nsmulAddMonoidHom (α := EP ℂ) 2
    have hf : {z | A^[1] z = 0}.Finite := finite_two_torsion
    apply (finite_fibers A hf ih).subset
    intro x hx
    change (2:ℕ)^n • (2 • x) = 0
    change (2:ℕ)^(n+1) • x = 0 at hx
    rwa [pow_succ,mul_smul] at hx

theorem normal_periods (t : ℂ) : (periods (normalCurve t)).Finite := by
  have hf := finite_two_power_torsion 5
  apply (hf.prod hf).subset
  rintro ⟨x,y⟩ h
  exact normal_period_killed h

lemma xLift_zero_fixed : xLift 0 = - xLift 0 := by
  have h := xPair_xLift 0
  generalize xLift 0 = P at h ⊢
  cases P with
  | zero => rfl
  | some x y e =>
    have hx : x = 0 := congrArg Prod.fst h
    have hy := (eqn x y).mp e
    simp [hx] at hy
    subst y
    simp only [Point.neg_some,negY_E,neg_zero]

theorem normal_fixed_fst (t : ℂ) : ∃ p ∈ normalCurve t, p.1 = -p.1 := by
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero
    (show (sliceSection t Complex.I).ncard ≠ 0 by rw [slice_count t Complex.I_sq]; decide)
  refine ⟨(xLift 0,x),?_,xLift_zero_fixed⟩
  change octicVanishing t (eta (xLift 0,x))
  rw [← projective_octic_zero t (seg_ne (xLift 0) x) (p := eta (xLift 0,x)) rfl]
  simpa only [pairSeg,point_vector,seg,xPair_xLift,mul_zero,zero_mul,mul_one,one_mul,
    zero_add,zero_sub,neg_mul_neg,sliceSection,Set.mem_ofPred_eq] using hx

theorem normal_fixed_snd (t : ℂ) : ∃ q ∈ normalCurve t, q.2 = -q.2 := by
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero
    (show (sliceSection t (-Complex.I)).ncard ≠ 0 by
      rw [slice_count t (by rw [neg_sq,Complex.I_sq])]; decide)
  refine ⟨(x,xLift 0),?_,xLift_zero_fixed⟩
  change octicVanishing t (eta (x,xLift 0))
  rw [← projective_octic_zero t (seg_ne x (xLift 0)) (p := eta (x,xLift 0)) rfl]
  simpa only [pairSeg,point_vector,seg,xPair_xLift,mul_zero,mul_one,add_zero,sub_zero,
    sliceSection,Set.mem_ofPred_eq] using hx

end DMM.CM
