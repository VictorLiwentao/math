import DMM.EllipticCM
import DMM.ScalarExtraction

/-! Fibres of the quotient and elementary isogeny properties used in
the translation-period argument. -/
noncomputable section
namespace DMM.CM
open WeierstrassCurve WeierstrassCurve.Affine Function Set
variable {K : Type*} [Field K] [CharZero K] {i : K}

omit [CharZero K] in
lemma xPair_fibre_bound (P : EP K) :
    {Q : EP K | ∃ c : K, c ≠ 0 ∧ xPair Q = c • xPair P}.ncard ≤ 2 := by
  have e : {Q : EP K | ∃ c : K, c ≠ 0 ∧ xPair Q = c • xPair P} = {P,-P} := by
    ext Q
    simp only [mem_ofPred_eq,xPair_fibres,mem_insert_iff,mem_singleton_iff]
  rw [e]
  simpa using ncard_insert_le P ({-P} : Set (EP K))

variable [DecidableEq K] [IsAlgClosed K]

theorem alpha_surj (hi : i^2 = -1) : Surjective (alpha hi) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,map_zero _⟩
  | some u v h =>
    obtain ⟨x,hb,hx⟩ := lat_preimage hi u
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) (by decide : 0 < 2)
    let P := Point.some _ _ ((eqn x y).mpr hy)
    have e : latPair i (xPair P) = b i x 1 • xPair (Point.some _ _ h) := by
      apply Prod.ext
      · exact ((div_eq_iff hb).mp hx).trans (mul_comm _ _)
      · exact (mul_one _).symm
    obtain ⟨c,hc,hf⟩ := lattes_semiconjugate hi P
    have sign : alpha hi P = Point.some _ _ h ∨ alpha hi P = -Point.some _ _ h := by
      apply (xPair_fibres _ _).mp
      refine ⟨c⁻¹ * b i x 1,mul_ne_zero (inv_ne_zero hc) hb,?_⟩
      rw [mul_smul,← e,hf,inv_smul_smul₀ hc]
    rcases sign with h'|h'
    · exact ⟨P,h'⟩
    · exact ⟨-P,by rw [map_neg,h',neg_neg]⟩

theorem alpha_kernel (hi : i^2 = -1) : ∃ P : EP K, P ≠ 0 ∧ alpha hi P = 0 := by
  have ni : 2+i ≠ 0 := by
    intro h
    have hz : (5 : K) = 0 := by linear_combination (2-i)*h + hi
    norm_num at hz
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (i/(2+i)) (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) (by decide : 0 < 2)
  let P := Point.some _ _ ((eqn x y).mpr hy)
  refine ⟨P,Point.some_ne_zero _,?_⟩
  have hb : b i x 1 = 0 := by simp [b,hx,mul_div_cancel₀ _ ni]
  obtain ⟨c,hc,e⟩ := lattes_semiconjugate hi P
  have he : b i x 1 = c * (xPair (alpha hi P)).2 := congrArg Prod.snd e
  rw [hb] at he
  cases h : alpha hi P with
  | zero => rfl
  | some u v k =>
    rw [h] at he
    exact (hc ((mul_one _).symm.trans he.symm)).elim
end DMM.CM
