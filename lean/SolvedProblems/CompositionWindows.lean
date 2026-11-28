module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace CompositionCuts

open Polynomial Finset
abbrev Poly := Polynomial ℤ

/-- The n units occupy [0,n]. A composition is determined by its cuts at
the strictly interior integer boundaries; irrelevant exterior positions are ignored. -/
def probability (n : ℕ) (cuts : Finset ℕ) (i : ℕ) : Poly :=
  if 0 < i ∧ i < n then (if i ∈ cuts then X else 1) else 0

/-- Product of the probabilities of removing the k internal boundaries of
a block of k+1 units beginning immediately after a. -/
def window (p : ℕ → Poly) (a k : ℕ) : Poly := ∏ j ∈ range k, p (a+1+j)

def windows (n : ℕ) (p : ℕ → Poly) (k : ℕ) : Poly := ∑ a ∈ range n, window p a k

/-- The boundary deletion probability is zero at both compulsory endpoints.
A block is an actual part exactly when the two ends are retained and all its
interior boundaries are deleted. Independence gives its contribution below. -/
def parts (n : ℕ) (p : ℕ → Poly) (k : ℕ) : Poly :=
  ∑ a ∈ range n, (1-p a)*window p a k*(1-p (a+1+k))

theorem grow_right (p : ℕ → Poly) (a k : ℕ) :
    window p a (k+1) = window p a k * p (a+1+k) := prod_range_succ _ _

theorem grow_left (p : ℕ → Poly) (a k : ℕ) :
    window p a (k+1) = p (a+1) * window p (a+1) k := by
  rw [window,prod_range_succ',mul_comm]
  simp only [Nat.add_zero]
  congr 1
  unfold window
  apply prod_congr rfl
  intro j _
  congr 1
  omega

theorem shift (n : ℕ) (f : ℕ → Poly) (zero : f 0 = 0) (last : f n = 0) :
    ∑ a ∈ range n, f a = ∑ a ∈ range n, f (a+1) := by
  have a := sum_range_succ f n
  have b := sum_range_succ' f n
  rw [last,add_zero] at a
  rw [zero,add_zero] at b
  exact a.symm.trans b

theorem left_sum (n : ℕ) (p : ℕ → Poly) (p0 : p 0 = 0) (pn : p n = 0) (k : ℕ) :
    ∑ a ∈ range n, p a * window p a k = windows n p (k+1) := by
  rw [shift n (fun a => p a * window p a k) (by simp [p0]) (by simp [pn])]
  simp only [windows,grow_left]

/-- The coefficients of ζ are the finite second differences of interval
expectations. This calculation is valid over the full polynomial ring. -/
theorem differences (n : ℕ) (p : ℕ → Poly) (p0 : p 0 = 0) (pn : p n = 0) (k : ℕ) :
    parts n p k = windows n p k - 2*windows n p (k+1) + windows n p (k+2) := by
  have localEq (a : ℕ) : (1-p a)*window p a k*(1-p (a+1+k)) =
      window p a k - window p a (k+1) - p a * window p a k + p a * window p a (k+1) := by
    rw [grow_right]; ring
  simp only [parts,localEq,sum_add_distrib,sum_sub_distrib,left_sum n p p0 pn]
  change windows n p k - windows n p (k+1) - windows n p (k+1) + windows n p (k+2) = _
  ring

def ones (cuts : Finset ℕ) (a k : ℕ) := ((range k).filter (fun j => a+1+j ∈ cuts)).card

theorem window_monomial (n : ℕ) (cuts : Finset ℕ) (a k : ℕ) (ha : a < n) :
    window (probability n cuts) a k = if a+k < n then X^(ones cuts a k) else 0 := by
  induction k with
  | zero => simp [window,ones,ha]
  | succ k ih =>
    rw [grow_right,ih]
    have eq : a+1+k = a+(k+1) := by omega
    by_cases h : a+(k+1) < n
    · have prev : a+k < n := by omega
      have ht : 0 < a+1+k ∧ a+1+k < n := by omega
      have fresh : k ∉ (range k).filter (fun j => a+1+j ∈ cuts) := by simp
      by_cases mem : a+1+k ∈ cuts <;>
        simp [probability,ht,h,prev,ones,Finset.range_add_one,filter_insert,mem,fresh,pow_succ]
    · by_cases prev : a+k < n <;> simp [probability,eq,prev,h]

def profile (n : ℕ) (cuts : Finset ℕ) (k : ℕ) : Poly := windows n (probability n cuts) k
def zeta (n : ℕ) (cuts : Finset ℕ) (k : ℕ) : Poly := parts n (probability n cuts) k

/-- Multiplicity of length-k cut-word substrings with b ones. The k=0 row
counts the n single units, making ground size explicit. -/
def spectrum (n : ℕ) (cuts : Finset ℕ) (k b : ℕ) :=
  ((range n).filter (fun a => a+k < n ∧ ones cuts a k = b)).card

theorem coeff_profile (n : ℕ) (cuts : Finset ℕ) (k b : ℕ) :
    (profile n cuts k).coeff b = (spectrum n cuts k b : ℤ) := by
  classical
  simp only [profile,windows,finsetSum_coeff]
  calc (∑ a ∈ range n, (window (probability n cuts) a k).coeff b) =
      ∑ a ∈ range n, (if a+k < n ∧ ones cuts a k = b then (1 : ℤ) else 0) := by
        apply sum_congr rfl
        intro a ha
        rw [window_monomial n cuts a k (mem_range.mp ha)]
        by_cases h : a+k < n <;> by_cases e : ones cuts a k = b <;> simp [h,e,coeff_X_pow,eq_comm] <;> tauto
     _ = _ := by simp [spectrum,Finset.sum_boole]

theorem vanishes {n k : ℕ} (cuts : Finset ℕ) (h : n ≤ k) : profile n cuts k = 0 := by
  unfold profile windows
  apply sum_eq_zero
  intro a ha
  rw [window_monomial n cuts a k (mem_range.mp ha),ite_eq_right_iff.mpr (fun h => by omega)]

theorem same_profile {n m : ℕ} {A B : Finset ℕ} :
    zeta n A = zeta m B ↔ profile n A = profile m B := by
  have form (n : ℕ) (A : Finset ℕ) (k : ℕ) :
      zeta n A k = profile n A k - 2*profile n A (k+1) + profile n A (k+2) :=
    differences n _ (by simp [probability]) (by simp [probability]) k
  constructor
  · intro hz
    funext k
    induction bound : max n m - k using Nat.strong_induction_on generalizing k with
    | h d ih =>
      by_cases large : max n m ≤ k
      · rw [vanishes _ ((le_max_left ..).trans large),vanishes _ ((le_max_right ..).trans large)]
      · have h1 : profile n A (k+1) = profile m B (k+1) := ih _ (by omega) _ rfl
        have h2 : profile n A (k+2) = profile m B (k+2) := ih _ (by omega) _ rfl
        have he := congrFun hz k
        rw [form,form,h1,h2] at he
        exact sub_left_inj.mp (add_right_cancel he)
  · intro h; funext k; rw [form,form,h]

/-- Zeta equality for two arbitrary ground sizes is equivalent to equality
of the complete length/number-of-ones substring histograms. -/
theorem characterization {n m : ℕ} {A B : Finset ℕ} :
    zeta n A = zeta m B ↔ ∀ k b, spectrum n A k b = spectrum m B k b := by
  rw [same_profile]
  constructor
  · intro h k b
    have e := congrArg (fun f : ℕ → Poly => (f k).coeff b) h
    change (profile n A k).coeff b = (profile m B k).coeff b at e
    simpa only [coeff_profile,Int.natCast_inj] using e
  · intro h; funext k; ext b
    simp only [coeff_profile,h]

end CompositionCuts
