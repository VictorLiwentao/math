module

public import SolvedProblems.RootedEnumeratorShift
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace RootedEnumerator

open Polynomial

def Proportional (p q : AlphabetRing) := ∃ c : ℂ, c ≠ 0 ∧ p = scalar c * q

theorem Proportional.refl (p : AlphabetRing) : Proportional p p :=
  ⟨1,one_ne_zero,by simp [scalar]⟩

theorem Proportional.symm {p q : AlphabetRing} (h : Proportional p q) : Proportional q p := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,by simp [scalar,← mul_assoc,← map_mul,hc]⟩

theorem Proportional.trans {p q r : AlphabetRing} (h : Proportional p q) (h' : Proportional q r) : Proportional p r := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := h'
  exact ⟨c*d,mul_ne_zero hc hd,by simp [scalar,mul_assoc]⟩

def projectiveSetoid : Setoid AlphabetRing := ⟨Proportional,⟨Proportional.refl,Proportional.symm,Proportional.trans⟩⟩

noncomputable def branchClass (b : Branch) : Quotient projectiveSetoid := Quotient.mk _ (value b)

theorem cancel_pair {u v p q : AlphabetRing} (hv : v ≠ 0) (h : Proportional u v)
    (h' : Proportional (u*p) (v*q)) : Proportional p q := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,h'⟩ := h'
  have eq : scalar a * p = scalar b * q := by
    apply mul_left_cancel₀ hv
    calc
      v * (scalar a * p) = scalar a * v * p := by ring
      _ = scalar b * (v*q) := h'
      _ = v * (scalar b * q) := by ring
  refine ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hb,?_⟩
  calc
    p = scalar a⁻¹ * (scalar a * p) := by simp [scalar,← mul_assoc,← map_mul,ha]
    _ = scalar (a⁻¹*b) * q := by rw [eq]; simp [scalar,mul_assoc]

/-- A branch of maximal size in a proportional product has a proportional
partner on the other side. Repetition of a single geometric alphabet block
turns the maximal branches into linear factors in the repetition parameter. -/
theorem maximal_partner (l r : Multiset Branch) (b : Branch) (hb : b ∈ l)
    (hl : ∀ a ∈ l, a.2.size ≤ b.2.size) (hr : ∀ a ∈ r, a.2.size ≤ b.2.size)
    (h : Proportional (treeProduct l) (treeProduct r)) : ∃ a ∈ r, Proportional (value b) (value a) := by
  classical
  let n := b.2.size
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n b.2.size_pos.ne'
  let j := jump ζ n b.2
  have hj : j ≠ 0 := by
    change (n : ℂ) * _ ≠ 0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr b.2.size_pos.ne') (by simp [n,b.2.numerator_ne hz le_rfl])
  let u := -value b * scalar j⁻¹
  have hroot : (branchPoly ζ n b).eval u = 0 := by
    simp only [branchPoly,eval_add,eval_C,eval_mul,eval_X]
    change value b + (- value b * scalar j⁻¹) * scalar j = 0
    simp [scalar,mul_assoc,← map_mul,hj]
  obtain ⟨c,hc,he⟩ := h
  have eq := congrArg (Polynomial.eval u) (shifted_eq hz l r hl hr c he)
  rw [eval_mul,eval_C] at eq
  have lem (m : Multiset Branch) :
      (shiftedProduct ζ n m).eval u = 0 ↔ ∃ a ∈ m, (branchPoly ζ n a).eval u = 0 := by
    simp [shiftedProduct,eval_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map]
  have zr := mul_eq_zero.mp (eq.symm.trans ((lem l).mpr ⟨b,hb,hroot⟩))
  obtain ⟨a,ha,hs⟩ := (lem r).mp (zr.resolve_left (scalar_ne hc))
  let d := jump ζ n a.2
  change (C (value a) + X*C (scalar d)).eval u = 0 at hs
  simp only [eval_add,eval_C,eval_mul,eval_X] at hs
  have hd : d ≠ 0 := by
    intro hd
    rw [hd] at hs
    exact branch_ne_zero a.1 a.2 (by simpa [scalar,value] using hs)
  refine ⟨a,ha,Proportional.symm ⟨j⁻¹*d,mul_ne_zero (inv_ne_zero hj) hd,?_⟩⟩
  change value a + (- value b * scalar j⁻¹) * scalar d = 0 at hs
  have hmul : scalar (j⁻¹*d) = scalar j⁻¹ * scalar d := map_mul .. 
  rw [hmul]
  linear_combination hs

/-- Equality up to nonzero scalar recovers the multiset of projective branch
functions, with every multiplicity. -/
theorem recover_classes (l r : Multiset Branch) (h : Proportional (treeProduct l) (treeProduct r)) :
    l.map branchClass = r.map branchClass := by
  classical
  by_cases empty : l+r=0
  · obtain ⟨hl,hr⟩ : l = 0 ∧ r = 0 := by simpa using empty
    simp [hl,hr]
  obtain ⟨b,hb,maximal⟩ := Multiset.exists_max_image (fun b : Branch => b.2.size) empty
  have hl a (ha : a ∈ l) := maximal a (Multiset.mem_add.mpr (Or.inl ha))
  have hr a (ha : a ∈ r) := maximal a (Multiset.mem_add.mpr (Or.inr ha))
  have pair : ∃ x ∈ l, ∃ y ∈ r, Proportional (value x) (value y) := by
    rcases Multiset.mem_add.mp hb with hb | hb
    · obtain ⟨a,ha,hab⟩ := maximal_partner l r b hb hl hr h
      exact ⟨b,hb,a,ha,hab⟩
    · obtain ⟨a,ha,hab⟩ := maximal_partner r l b hb hr hl h.symm
      exact ⟨a,ha,b,hb,hab.symm⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := pair
  obtain ⟨l',rfl⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨r',rfl⟩ := Multiset.exists_cons_of_mem hy
  have rest := cancel_pair (branch_ne_zero y.1 y.2) hxy (show Proportional (value x * treeProduct l')
    (value y * treeProduct r') by simpa [treeProduct] using h)
  have same : branchClass x = branchClass y := Quotient.sound hxy
  rw [Multiset.map_cons,Multiset.map_cons,same,recover_classes l' r' rest]
termination_by l.card
decreasing_by simp_all

end RootedEnumerator
