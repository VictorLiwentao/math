import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.FieldTheory.Separable

/-! A generic pencil cuts a base-free map from the projective line
in distinct finite points avoiding the four branch values. -/
namespace DMM.CM
open Set Polynomial
noncomputable section

def rootSet (p : ℂ[X]) := {x | p.eval x = 0}

lemma rootSet_eq (p : ℂ[X]) (hp : p ≠ 0) :
    rootSet p = (↑p.roots.toFinset : Set ℂ) := by
  ext x
  simp [rootSet,mem_roots hp,IsRoot.def]

lemma rootSet_finite (p : ℂ[X]) (hp : p ≠ 0) : (rootSet p).Finite := by
  rw [rootSet_eq p hp]
  exact Finset.finite_toSet _

lemma rootSet_ncard (p : ℂ[X]) (hp : p ≠ 0) (hs : p.Separable) :
    (rootSet p).ncard = p.natDegree := by
  rw [rootSet_eq p hp,ncard_coe_finset,Multiset.toFinset_card_of_nodup (nodup_roots hs),
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots]

lemma rootSet_upper (p : ℂ[X]) (hp : p ≠ 0) :
    (rootSet p).ncard ≤ p.natDegree := by
  rw [rootSet_eq p hp,ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

lemma cp_roots (f g : ℂ[X]) :
    IsCoprime f g ↔ ∀ x : ℂ, f.eval x ≠ 0 ∨ g.eval x ≠ 0 := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  simp [aeval_def]

lemma avoid_ratio {a b t : ℂ} (h : t ≠ -a / b) (nz : a ≠ 0 ∨ b ≠ 0) :
    a + t*b ≠ 0 := by
  intro e
  by_cases hb : b = 0
  · exact (nz.resolve_right (not_not.mpr hb)) (by simpa [hb] using e)
  apply h
  rw [eq_div_iff hb]
  linear_combination e

theorem simple_pencil (f g : ℂ[X]) (cp : IsCoprime f g) (hd : f.natDegree ≠ 0)
    (extra : Set ℂ) (he : extra.Finite) :
    ∃ t ∉ extra, (f + C t * g).Separable ∧ ∀ x ∈ rootSet (f + C t * g), x^3-x ≠ 0 := by
  have nw : wronskian f g ≠ 0 := by
    intro e
    exact (derivative_ne_zero.mpr hd) (cp.wronskian_eq_zero_iff.mp e).1
  let H := rootSet (wronskian f g) ∪ ({0,1,-1} : Set ℂ)
  have hf : H.Finite := (rootSet_finite _ nw).union (by simp)
  let R (x : ℂ) := -f.eval x / g.eval x
  obtain ⟨t,ht⟩ := (he.union (hf.image R)).exists_notMem
  have miss (x : ℂ) (hx : x ∈ H) : (f + C t * g).eval x ≠ 0 := by
    rw [eval_add,eval_mul,eval_C]
    exact avoid_ratio (fun e => ht (Or.inr ⟨x,hx,e.symm⟩)) ((cp_roots _ _).mp cp x)
  refine ⟨t,fun h => ht (Or.inl h),?_,?_⟩
  · rw [separable_def,cp_roots]
    intro x
    by_cases h : (f + C t * g).eval x = 0
    · right
      intro h'
      apply miss x _ h
      left
      change (wronskian f g).eval x = 0
      simp only [wronskian,eval_sub,eval_mul]
      simp only [map_add,derivative_C_mul,eval_add,eval_mul,eval_C] at h h'
      linear_combination (derivative g).eval x * h - g.eval x * h'
    · exact Or.inl h
  · intro x hx e
    apply miss x _ hx
    right
    have e' : x * (x-1) * (x+1) = 0 := by linear_combination e
    simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at e'
    simpa [or_assoc] using e'

end
end DMM.CM
