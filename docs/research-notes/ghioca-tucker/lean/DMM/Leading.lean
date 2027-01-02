import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Comparing leading normal coefficients in the homogeneous coordinate
ring. F and G act by substitution. π restricts a form to the quadric.
The target hypersurface need not be smooth. -/
namespace DMM

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

/-- F is a positive return iterate and G is either power of the witness.
The orders e and s are initially allowed to be any positive integers.
The scalar c accounts for the choice of homogeneous lifts. -/
theorem leading_term (F G : R →+* R) (π : R →+* S) (q P B K H c : R)
    {e s : ℕ} (he : 0 < e) (hs : 0 < s)
    (hq : q ≠ 0) (hq' : π q = 0)
    (hf : F q = q * B) (hp : F P = P^s * K) (hg : G P = q^e * H)
    (comm : F (G P) = c * G (F P))
    (hb : π B ≠ 0) (hh : π (F H) ≠ 0) :
    s = 1 ∧ π B ^ e * π (F H) = π c * (π H * π (G K)) := by
  have h := comm
  rw [hg,hp,map_mul,map_mul,map_pow,map_pow,hf,hg,mul_pow] at h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add,pow_one] at h
  have cut : B^e * F H = c * (H * ((q^e * H)^n * G K)) := by
    apply mul_left_cancel₀ (pow_ne_zero e hq)
    calc
      _ = q^e * B^e * F H := by ring
      _ = _ := h
      _ = _ := by ring
  have onQ := congrArg π cut
  simp only [map_mul,map_pow,hq',zero_pow he.ne',zero_mul] at onQ
  cases n with
  | zero => simpa using onQ
  | succ n =>
    have bad : π B ^ e * π (F H) = 0 := by simpa using onQ
    exact (mul_ne_zero (pow_ne_zero _ hb) hh bad).elim

/-- Order of a nonzero restricted homogeneous section along a fixed
prime after pullback. These two rules concern multiplication alone. -/
structure SectionOrder (S : Type*) [CommRing S] where
  val : S → ℤ
  one : val 1 = 0
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y

lemma order_pow (v : SectionOrder S) {x : S} (hx : x ≠ 0) (n : ℕ) :
    v.val (x^n) = (n:ℤ)*v.val x := by
  induction n with
  | zero => simp [v.one]
  | succ n ih =>
    rw [pow_succ,v.mul _ _ (pow_ne_zero _ hx) hx,ih]
    push_cast
    ring

lemma order_prod (v : SectionOrder S) (x : ℕ → S) (n : ℕ)
    (hx : ∀ i < n, x i ≠ 0) :
    (∏ i ∈ Finset.range n, x i) ≠ 0 ∧
    v.val (∏ i ∈ Finset.range n, x i) = ∑ i ∈ Finset.range n, v.val (x i) := by
  induction n with
  | zero => simp [v.one]
  | succ n ih =>
    obtain ⟨hn,he⟩ := ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have h := hx n (Nat.lt_succ_self _)
    rw [Finset.prod_range_succ,Finset.sum_range_succ,v.mul _ _ hn h,he]
    exact ⟨mul_ne_zero hn h,rfl⟩

/-- Derive the coefficient identity (5.3) from substitutions before
cancellation, with the multiplicative rule for section orders. -/
theorem leading_order (F G : R →+* R) (π : R →+* S) (q P B K H c : R)
    {e s : ℕ} (he : 0 < e) (hs : 0 < s)
    (hq : q ≠ 0) (hq' : π q = 0)
    (hf : F q = q * B) (hp : F P = P^s * K) (hg : G P = q^e * H)
    (comm : F (G P) = c * G (F P)) (hh : π (F H) ≠ 0)
    (v : SectionOrder S) (hc : v.val (π c) = 0)
    (b : ℕ → S) (N : ℕ) (hB : π B = ∏ i ∈ Finset.range N, b i)
    (hb : ∀ i < N, b i ≠ 0) :
    s = 1 ∧ (e:ℤ) * ∑ i ∈ Finset.range N, v.val (b i) + v.val (π (F H)) =
      v.val (π H) + v.val (π (G K)) := by
  obtain ⟨hn,ho⟩ := order_prod v b N hb
  rw [← hB] at hn ho
  obtain ⟨hs',eq⟩ := leading_term F G π q P B K H c he hs hq hq' hf hp hg comm hn hh
  have ne : π c * (π H * π (G K)) ≠ 0 := eq ▸ mul_ne_zero (pow_ne_zero _ hn) hh
  obtain ⟨nc,nj⟩ := mul_ne_zero_iff.mp ne
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp nj
  have val := congrArg v.val eq
  rw [v.mul _ _ (pow_ne_zero _ hn) hh,v.mul _ _ nc nj,v.mul _ _ na nb,
    order_pow v hn,ho,hc,zero_add] at val
  exact ⟨hs',val⟩

end DMM
