import DMM.Directions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! Numerical and finite-support parts of the transverse obstruction.
`P` indexes prime curves on the covering surface. The geometric construction
of the comparison maps, degrees and pullback identities is a separate input. -/
namespace DMM
open Finset
noncomputable section

def rotated (B : Set ℂ) (j : ℕ) := (fun x => rho^j * x) '' B

/-- Riemann--Hurwitz count, with total ramification listed by branch value. -/
theorem three_values {ι : Type*} (B : Finset ι) {d g : ℕ} (hd : 0 < d)
    (hg : 1 < g) (e : ι → ℕ) (h : ∀ i ∈ B, e i < d)
    (hRH : ∑ i ∈ B, e i = 2*d+2*g-2) : 3 ≤ B.card := by
  have hle : ∑ i ∈ B, e i ≤ ∑ _i ∈ B, (d-1) :=
    sum_le_sum (fun i hi => Nat.le_sub_one_of_lt (h i hi))
  rw [sum_const, smul_eq_mul] at hle
  by_contra! bad
  have := Nat.mul_le_mul_right (d-1) (show B.card ≤ 2 by omega)
  omega

/-- The two restrictions to a common curve would be étale covers of the same
curve. Their tangent pullbacks scale area by the ratio of polarization degrees. -/
theorem cover_contradiction {a b : ℕ} {l r s H area : ℝ}
    (hab : a < b) (hl : 1 < l) (hr : 0 < r) (hh : 0 < H) (ha : 0 < area)
    (euler : r * H = s * H)
    (mass : l ^ a * (r * area) = l ^ b * (s * area)) : False := by
  have hrs := mul_right_cancel₀ hh.ne' euler
  subst s
  exact (pow_lt_pow_right₀ hl hab).ne (mul_right_cancel₀ (mul_pos hr ha).ne' mass)

/-- A return up to translation would induce a self-cover of degree 5^t. -/
theorem no_self_cover {t h : ℕ} (ht : 0 < t) (hh : 0 < h)
    (euler : 5 ^ t * h = h) : False := by
  have hlt : (1:ℕ) < 5^t := one_lt_pow₀ (by decide) ht.ne'
  have := Nat.mul_lt_mul_of_pos_right hlt hh
  rw [one_mul,euler] at this
  exact lt_irrefl _ this

/-- Comparing the orders along the invariant quadric. -/
theorem transverse_order {e s : ℕ} (he : 0 < e) (h : e = s * e) : s = 1 := by
  exact Nat.eq_of_mul_eq_mul_right he (by simpa using h.symm : s * e = 1 * e)

/-- The two leading coefficients give the same last term after pullback.
The difference D of the residual coefficients is fixed independently of N. -/
theorem subtract_orders {x y p q p' q' k : ℤ}
    (h₁ : x + p' = p + k) (h₂ : y + q' = q + k) :
    x - y = p - q - (p' - q') := by omega

variable {P : Type*}

/-- The obstruction only needs to test N=m*n for n>0. All sums
are coefficients of effective divisors, not their cohomology classes. -/
theorem support_contradiction (U V : ℕ → P → ℤ) (T : P → P) (D : P → ℤ)
    (hD : {p | D p ≠ 0}.Finite)
    (hn : ∀ j, ∃ p, 0 < U j p)
    (hu : ∀ j p, 0 ≤ U j p)
    (hs : ∀ j k p, 0 < U j p → 0 < U k p → j = k)
    (hv : ∀ j k p, 0 < U j p → V k p = 0)
    (hw : ∀ j p, 0 < U j p → Function.Injective (fun n : ℕ => T^[n] p))
    {m ea eb : ℕ} (hm : 0 < m) (ha : 0 < ea)
    (idn : ∀ n : ℕ, 0 < n → ∀ p,
      (ea : ℤ) * ∑ i ∈ range (m*n), U i p - (eb : ℤ) * ∑ i ∈ range (m*n), V i p =
        D p - D (T^[n] p)) : False := by
  choose J hJ using hn
  have inj : Function.Injective J := by
    intro i j e
    exact hs i j (J j) (e ▸ hJ i) (hJ j)
  have ex : ∃ j, D (J j) = 0 := by
    by_contra! h
    exact Set.infinite_range_of_injective inj (hD.subset (by rintro _ ⟨i,rfl⟩; exact h i))
  obtain ⟨j, hj⟩ := ex
  let orbit (n : ℕ) := T^[n+j+1] (J j)
  have hi : Function.Injective orbit := by
    intro i k e
    have : i+j+1 = k+j+1 := hw j (J j) (hJ j) e
    omega
  apply Set.infinite_range_of_injective hi
  apply hD.subset
  rintro _ ⟨i,rfl⟩
  change D (T^[i+j+1] (J j)) ≠ 0
  intro hzero
  have h := idn (i+j+1) (by omega) (J j)
  have mem : j ∈ range (m*(i+j+1)) := by
    rw [mem_range]
    have := Nat.mul_le_mul_right (i+j+1) hm
    omega
  have up : 0 < ∑ k ∈ range (m*(i+j+1)), U k (J j) :=
    sum_pos' (fun k _ => hu k _) ⟨j,mem,hJ j⟩
  have vz : ∑ k ∈ range (m*(i+j+1)), V k (J j) = 0 :=
    sum_eq_zero (fun k _ => hv j k _ (hJ j))
  rw [vz,mul_zero,sub_zero,hj,hzero,sub_zero] at h
  exact (mul_pos (show (0:ℤ) < ea by exact_mod_cast ha) up).ne' h

/-- A numerical record for *each* prime in one of the two pullbacks.
H is 2g(C)-2, A the area of C, χ the positive Euler defect of the
component and M its area in the u-coordinates. The last equation
keeps track of the rescaling of the two invariant forms. -/
def Sheet (H A χ M scale : ℝ) (j : ℕ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ χ = d * H ∧ d * A = 5^j * scale * M

/-- Consequences of the rotation on branch values for an immersed
normalization under each positive return. -/
lemma forward_injective {T : P → P} {p : P} {m : ℕ} (hm : 0 < m)
    (S : P → Set ℂ) (hf : (S p).Finite) (hn : ∃ z ∈ S p, z ≠ 0)
    (rot : ∀ n : ℕ, S (T^[n] p) = rotated (S p) (m*n)) :
    Function.Injective (fun n : ℕ => T^[n] p) := by
  obtain ⟨z,hz,hz'⟩ := hn
  intro i k eq
  apply Nat.eq_of_mul_eq_mul_left hm
  exact branch_index hf hz hz' ((rot i).symm.trans ((congrArg S eq).trans (rot k)))

/-- Divisor obstruction. The hypotheses are separate data about each list,
including branch values S and degrees, and two uncancelled identities.
No disjointness or orbit infinitude is assumed. -/
theorem divisor_obstruction
    (U V : ℕ → P → ℤ) (T : P → P) (Ra Rb : P → ℤ) (K : ℕ → P → ℤ)
    (hRa : {p | Ra p ≠ 0}.Finite) (hRb : {p | Rb p ≠ 0}.Finite)
    (S : P → Set ℂ) (base : Set ℂ)
    (hn : ∀ j, ∃ p, 0 < U j p)
    (hu : ∀ j p, 0 ≤ U j p) (hv : ∀ j p, 0 ≤ V j p)
    {a b : ℕ} {l σ H A : ℝ} (hab : a < b) (hl : 1 < l)
    (scale : l^b * σ = l^a) (hh : 0 < H) (ha : 0 < A)
    (χ M : P → ℝ)
    (first : ∀ j p, 0 < U j p → rotated (S p) j = base ∧
      Sheet H A (χ p) (M p) 1 j)
    (second : ∀ j p, 0 < V j p → rotated (S p) j = base ∧
      Sheet H A (χ p) (M p) σ j)
    {m ea eb : ℕ} (hm : 0 < m) (hea : 0 < ea)
    (forward : ∀ j p, 0 < U j p → (S p).Finite ∧ (∃ z ∈ S p, z ≠ 0) ∧
      ∀ n : ℕ, S (T^[n] p) = rotated (S p) (m*n))
    (left : ∀ n : ℕ, 0 < n → ∀ p, (ea : ℤ) * ∑ i ∈ range (m*n), U i p +
        Ra (T^[n] p) = Ra p + K n p)
    (right : ∀ n : ℕ, 0 < n → ∀ p, (eb : ℤ) * ∑ i ∈ range (m*n), V i p +
        Rb (T^[n] p) = Rb p + K n p) : False := by
  have idx : ∀ j k p, 0 < U j p → rotated (S p) k = base → j = k := by
    intro j k p hp eq
    obtain ⟨hf,⟨z,hz,hz'⟩,_⟩ := forward j p hp
    exact branch_index hf hz hz' ((first j p hp).1.trans eq.symm)
  apply support_contradiction U V T (fun p => Ra p - Rb p) _ hn hu _ _ _ hm hea (eb := eb)
  · intro n hn' p
    exact subtract_orders (left n hn' p) (right n hn' p)
  · apply (hRa.union hRb).subset
    intro p hp
    change Ra p - Rb p ≠ 0 at hp
    change Ra p ≠ 0 ∨ Rb p ≠ 0
    omega
  · intro j k p h1 h2
    exact idx j k p h1 (first k p h2).1
  · intro j k p h1
    by_contra h2
    obtain ⟨eq,s,_,hs,es⟩ := second k p ((hv k p).lt_of_ne (Ne.symm h2))
    have hjk := idx j k p h1 eq
    subst k
    obtain ⟨_,r,hr,hr',er⟩ := first j p h1
    apply cover_contradiction hab hl hr hh ha (hr'.symm.trans hs)
    rw [er,es,← scale]
    ring
  · intro j p hp
    obtain ⟨hf,hex,he⟩ := forward j p hp
    exact forward_injective hm S hf hex he

end
end DMM
