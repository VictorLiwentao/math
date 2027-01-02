import DMM.EllipticLattes
import Mathlib.Tactic.Abel

/-! The x-map realizes the quotient by ±1. The two descended maps
come from commuting group endomorphisms whose product is [5]. -/
noncomputable section
namespace DMM.CM
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K] {i : K}

lemma xPair_surjective [IsAlgClosed K] (v : K × K) (hv : v ≠ 0) :
    ∃ P : EP K, ∃ c : K, c ≠ 0 ∧ v = c • xPair P := by
  by_cases h : v.2 = 0
  · refine ⟨.zero,v.1,fun e => hv (Prod.ext e h), ?_⟩
    exact Prod.ext (mul_one _).symm (h.trans (mul_zero _).symm)
  let x := v.1 / v.2
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) (by decide : 0 < 2)
  refine ⟨.some x y ((eqn x y).mpr hy),v.2,h,?_⟩
  exact Prod.ext (mul_div_cancel₀ v.1 h).symm (mul_one _).symm

omit [CharZero K] in
theorem xPair_fibres (P Q : EP K) :
    (∃ c : K, c ≠ 0 ∧ xPair P = c • xPair Q) ↔ P = Q ∨ P = -Q := by
  constructor
  · rintro ⟨c,hc,he⟩
    cases P with
    | zero =>
      cases Q with
      | zero => exact Or.inl rfl
      | some x y h =>
        have e' := congrArg Prod.snd he
        change (0 : K) = c * 1 at e'
        exact (hc (by rwa [mul_one,eq_comm] at e')).elim
    | some x y h =>
      cases Q with
      | zero =>
        have e := congrArg Prod.snd he
        change (1 : K) = c * 0 at e
        exact (one_ne_zero (e.trans (mul_zero c))).elim
      | some s t k =>
        apply Point.X_eq_iff.mp
        have e := congrArg Prod.snd he
        change (1 : K) = c * 1 at e
        rw [mul_one] at e
        rw [← e,one_smul] at he
        exact congrArg Prod.fst he
  · rintro (rfl|rfl)
    · exact ⟨1,one_ne_zero,(one_smul _ _).symm⟩
    · refine ⟨1,one_ne_zero,?_⟩
      rw [one_smul]
      cases Q <;> rfl

lemma rot_neg (hi : i^2 = -1) (hj : (-i)^2 = -1) (P : EP K) :
    rot hj P = -rot hi P := by
  cases P with
  | zero => rfl
  | some x y h => simp only [rot,Point.neg_some,negY_E,neg_mul]

variable [DecidableEq K]

theorem alpha_beta (hi : i^2 = -1) (hj : (-i)^2 = -1) (P : EP K) :
    alpha hi (alpha hj P) = (5 : ℕ) • P := by
  rw [alpha_apply hj,rot_neg hi hj,map_add,map_add,map_neg,alpha_apply,alpha_apply,rot_sq]
  abel

theorem beta_alpha (hi : i^2 = -1) (hj : (-i)^2 = -1) (P : EP K) :
    alpha hj (alpha hi P) = (5 : ℕ) • P := by
  rw [alpha_apply hi,map_add,map_add,alpha_apply,alpha_apply,rot_neg hi hj,rot_neg hi hj,rot_sq]
  abel

theorem alpha_commute (hi : i^2 = -1) (hj : (-i)^2 = -1) :
    Function.Commute (alpha hi) (alpha hj) := fun P =>
  (alpha_beta hi hj P).trans (beta_alpha hi hj P).symm

theorem lattes_iterate (hi : i^2 = -1) (n : ℕ) (P : EP K) :
    ∃ c : K, c ≠ 0 ∧ (latPair i)^[n] (xPair P) = c • xPair ((alpha hi)^[n] P) := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨d,hd,hf⟩ := lattes_semiconjugate hi ((alpha hi)^[n] P)
    refine ⟨c^5*d,mul_ne_zero (pow_ne_zero _ hc) hd,?_⟩
    rw [Function.iterate_succ_apply',he,lat_hom,hf,Function.iterate_succ_apply',mul_smul]
end DMM.CM
