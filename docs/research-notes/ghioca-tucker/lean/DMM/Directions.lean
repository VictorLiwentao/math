import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Basic

/-! Infinite order of the actual complex slope and the branch-value argument. -/
noncomputable section
namespace DMM
open Complex

def rho : ℂ := (2 - I) / (2 + I)

lemma plus_ne : (2 + I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

lemma minus_ne : (2 - I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

lemma rho_ne : rho ≠ 0 := div_ne_zero minus_ne plus_ne

/-- A finite-order unit and its inverse have integral sum, whereas the trace is 6/5. -/
theorem rho_not_torsion {n : ℕ} (hn : 0 < n) (e : rho ^ n = 1) : False := by
  have h1 : IsIntegral ℤ rho := IsIntegral.of_pow hn (by rw [e]; exact isIntegral_one)
  have h2 : IsIntegral ℤ rho⁻¹ := IsIntegral.of_pow hn (by rw [inv_pow,e,inv_one]; exact isIntegral_one)
  have ht : rho + rho⁻¹ = (6:ℂ)/5 := by
    unfold rho
    rw [inv_div]
    field_simp [plus_ne, minus_ne]
    linear_combination 16 * Complex.I_sq
  obtain ⟨k,hk⟩ := (h1.add h2).mem_range_ratCast_iff.mp
    ⟨6 / 5, by rw [ht]; norm_num⟩
  rw [ht] at hk
  have he : (k : ℂ) * 5 = 6 := (eq_div_iff (by norm_num : (5:ℂ) ≠ 0)).mp hk
  have : k * 5 = 6 := by exact_mod_cast he
  omega

theorem slope_inj : Function.Injective (fun n : ℕ => rho ^ n) := by
  have aux : ∀ j k : ℕ, j < k → rho ^ j ≠ rho ^ k := by
    intro j k h eq
    let d := k - j
    have hd : 0 < d := Nat.sub_pos_of_lt h
    rw [show k = d + j by dsimp [d]; omega] at eq
    rw [pow_add] at eq
    exact rho_not_torsion (by omega : 0 < d) (mul_right_cancel₀ (pow_ne_zero j rho_ne)
      (by rw [← eq, one_mul] : rho ^ d * rho ^ j = 1 * rho ^ j))
  intro j k h
  rcases lt_trichotomy j k with lt | eq | gt
  · exact (aux _ _ lt h).elim
  · exact eq
  · exact (aux _ _ gt h.symm).elim

/-- Sign changes on the two elliptic factors do not identify two distinct iterates. -/
theorem signed_slopes {j k : ℕ} (h : rho^j = rho^k ∨ rho^j = -(rho^k)) : j = k := by
  have eq : rho ^ (j*2) = rho ^ (k*2) := by
    rw [pow_mul,pow_mul]
    rcases h with h|h <;> simp [h]
  have := slope_inj eq
  omega

/-- Finite affine branch values other than zero and infinity
must escape under any nontrivial power of the slope. -/
theorem branch_step {S : Set ℂ} (hS : S.Finite) {z : ℂ} (hz : z ∈ S) (hn : z ≠ 0)
    {d : ℕ} (hd : 0 < d) (h : Set.MapsTo (fun y => rho ^ d * y) S S) : False := by
  let f (i : ℕ) := rho ^ (d*i) * z
  have hin : Set.range f ⊆ S := by
    rintro _ ⟨i,rfl⟩
    induction i with
    | zero => simpa [f] using hz
    | succ i ih =>
      have e : f (i+1) = rho ^ d * f i := by
        dsimp [f]; rw [Nat.mul_succ, pow_add]; ring
      rw [e]; exact h ih
  have hi : Function.Injective f := by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left hd (slope_inj (mul_right_cancel₀ hn e))
  exact Set.infinite_range_of_injective hi (hS.subset hin)

theorem branch_index {S : Set ℂ} (hS : S.Finite) {z : ℂ} (hz : z ∈ S) (hn : z ≠ 0)
    {j k : ℕ} (h : (fun x => rho^j * x) '' S = (fun x => rho^k * x) '' S) : j = k := by
  have aux : ∀ a b : ℕ, a < b →
      (fun x => rho^a * x) '' S ≠ (fun x => rho^b * x) '' S := by
    intro a b hab he
    apply branch_step hS hz hn (Nat.sub_pos_of_lt hab)
    intro x hx
    obtain ⟨y,hy,e⟩ := (show rho^b * x ∈ (fun x => rho^a * x) '' S from
      he.symm ▸ Set.mem_image_of_mem _ hx)
    have eq : rho ^ (b-a) * x = y := by
      apply mul_left_cancel₀ (pow_ne_zero a rho_ne)
      change rho^a * y = rho^b * x at e
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab.le,e]
    change rho ^ (b-a) * x ∈ S
    rw [eq]; exact hy
  rcases lt_trichotomy j k with lt | eq | gt
  · exact (aux _ _ lt h).elim
  · exact eq
  · exact (aux _ _ gt h.symm).elim

/-- A matrix fixing three distinct finite slopes is scalar. -/
theorem three_directions {a b c d x y z : ℂ}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h : ∀ t ∈ ({x,y,z} : Set ℂ), c + d*t = t*(a+b*t)) :
    b = 0 ∧ c = 0 ∧ d = a := by
  have aux : ∀ r s, r ≠ s → c+d*r = r*(a+b*r) → c+d*s = s*(a+b*s) →
      d-a = b*(r+s) := by
    intro r s hr er es
    apply mul_left_cancel₀ (sub_ne_zero.mpr hr)
    linear_combination er - es
  have h1 := aux x y hxy (h x (by simp)) (h y (by simp))
  have h2 := aux y z hyz (h y (by simp)) (h z (by simp))
  have hb : b = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxz)
    linear_combination h2 - h1
  subst b
  simp only [zero_mul, sub_eq_zero] at h1
  subst d
  exact ⟨rfl,by linear_combination h x (by simp),rfl⟩

end DMM
