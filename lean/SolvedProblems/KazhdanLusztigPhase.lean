module
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The circular phase filter in §2 of the #421 manuscript. The input counts
are integers, which is essential for the cyclotomic conjugacy step. -/
@[expose] public section
noncomputable section
namespace KLMasks
open Finset ZMod Polynomial
variable {L : ℕ} [NeZero L]

def offset (L : ℕ) (s : Finset ℕ) : ZMod L := ∑ p ∈ s, ((L / p : ℕ) : ZMod L)

/-- Even subsets contribute positively and odd subsets negatively. -/
def imbalance (c : ZMod L → ℤ) (j : ZMod L) : ℤ :=
  ∑ s ∈ L.primeFactors.powerset, (-1)^s.card * c (j - offset L s)

def frequency (c : ZMod L → ℤ) (k : ZMod L) : ℂ :=
  ∑ j, stdAddChar (j*k) * (c j : ℂ)

theorem char_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod L) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,prod_insert h,AddChar.map_add_eq_mul, ih]

theorem char_pow (k : ZMod L) (n : ℕ) :
    stdAddChar k ^ n = stdAddChar ((n : ZMod L) * k) := by
  rw [←AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

theorem char_primitive : IsPrimitiveRoot (stdAddChar (1 : ZMod L)) L := by
  constructor
  · rw [char_pow, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · intro n h
    rw [char_pow, mul_one, ← (stdAddChar (N := L)).map_zero_eq_one,
      injective_stdAddChar.eq_iff, natCast_eq_zero_iff] at h
    exact h

theorem primitive_frequency (c : ZMod L → ℤ) (k : ZMod L) (hk : k.val.Coprime L) :
    frequency c k = 0 ↔ frequency c 1 = 0 := by
  let P : ℚ[X] := ∑ j : ZMod L, X ^ j.val * C (c j : ℚ)
  have eval (x : ZMod L) : aeval (stdAddChar x) P = frequency c x := by
    simp [P,frequency, char_pow]
  have prim : IsPrimitiveRoot (stdAddChar k) L := by
    simpa only [char_pow,mul_one,natCast_zmod_val] using
      (char_primitive (L := L)).pow_of_coprime k.val hk
  rw [←eval, ←eval, ←minpoly.dvd_iff, ←minpoly.dvd_iff,
    ←cyclotomic_eq_minpoly_rat prim (NeZero.pos _),
    ←cyclotomic_eq_minpoly_rat char_primitive (NeZero.pos L)]

theorem filter_frequency (c : ZMod L → ℤ) (k : ZMod L) :
    frequency (imbalance c) k =
      (∏ p ∈ L.primeFactors, (1 - stdAddChar (((L / p : ℕ) : ZMod L)*k))) * frequency c k := by
  unfold frequency imbalance
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.prod_sub (fun _ => (1 : ℂ))]
  simp only [Finset.prod_const_one, mul_one, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (offset L s)) _ _ fun j => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul,
    AddChar.map_add_eq_mul, offset, Finset.sum_mul, char_sum]
  ring

theorem nonprimitive_zero (c : ZMod L → ℤ) (k : ZMod L) (hk : ¬ k.val.Coprime L) :
    frequency (imbalance c) k = 0 := by
  obtain ⟨p,hp,hk',hL⟩ := Nat.Prime.not_coprime_iff_dvd.mp hk
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hL,NeZero.ne L⟩
  have hz : ((L / p : ℕ) : ZMod L) * k = 0 := by
    have hd : L ∣ L / p * k.val := by
      obtain ⟨a,ha⟩ := hk'
      rw [ha, ←mul_assoc, Nat.div_mul_cancel hL]
      exact dvd_mul_right _ a
    simpa only [Nat.cast_mul,natCast_zmod_val] using (natCast_eq_zero_iff _ L).mpr hd
  rw [filter_frequency, Finset.prod_eq_zero hmem (by rw [hz,AddChar.map_zero_eq_one, sub_self]), zero_mul]

/-- The phase test detects exactly the nonzero coefficients at a primitive
root of unity, including for composite moduli and the empty matching. -/
theorem phase_filter (c : ZMod L → ℤ) :
    (∃ j, imbalance c j ≠ 0) ↔ frequency c 1 ≠ 0 := by
  have injective (d : ZMod L → ℤ) (h : ∀ k, frequency d k = 0) : ∀ j, d j = 0 := by
    have eq : dft (fun j => (d j : ℂ)) = 0 := by
      funext k
      simpa only [dft_apply, Pi.zero_apply, smul_eq_mul,frequency,mul_neg] using h (-k)
    have e := dft.injective (eq.trans (map_zero dft).symm)
    intro j
    exact_mod_cast (show (d j : ℂ) = 0 from congrFun e j)
  constructor
  · rintro ⟨j,hj⟩ h
    apply hj
    refine injective _ (fun k => ?_) j
    by_cases hk : k.val.Coprime L
    · rw [filter_frequency,(primitive_frequency c k hk).mpr h,mul_zero]
    · exact nonprimitive_zero c k hk
  · intro h
    by_contra! hz
    have he : frequency (imbalance c) 1 = 0 := by simp [frequency,hz]
    rw [filter_frequency] at he
    refine (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) h) he
    intro p hp
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [mul_one, sub_ne_zero, ne_comm, ← (stdAddChar (N := L)).map_zero_eq_one,
      Ne, injective_stdAddChar.eq_iff, natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos L) hd) pr.pos)
      (Nat.div_lt_self (NeZero.pos L) pr.one_lt)
end KLMasks
