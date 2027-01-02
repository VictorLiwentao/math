import DMM.HilbertAmbient
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The degree-n part of a principal homogeneous ideal is a shifted
copy of the ambient graded piece. -/
noncomputable section
namespace DMM.Hilbert
open MvPolynomial Module
variable {K : Type*} [Field K] {f p : Four K} {d n : ℕ}

lemma projection (hf : f.IsHomogeneous d) (hd : d ≤ n) (r : Four K) :
    homogeneousComponent n (f*r) = f * homogeneousComponent (n-d) r := by
  ext1 a
  rw [coeff_homogeneousComponent,coeff_mul,coeff_mul]
  have hz : (∑ _ ∈ Finset.antidiagonal a, (0:K)) = 0 := Finset.sum_const_zero
  rw [← hz,← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro b hb
  rw [coeff_homogeneousComponent]
  by_cases he : f.coeff b.1 = 0
  · simp [he]
  have hdeg : b.1.degree = d := by
    by_contra h
    apply he
    calc
      _ = (homogeneousComponent d f).coeff b.1 := by rw [homogeneousComponent_eq_self hf]
      _ = 0 := by rw [coeff_homogeneousComponent,ite_eq_right h]
  have ha : a.degree = d + b.2.degree := by
    rw [← Finset.mem_antidiagonal.mp hb,map_add,hdeg]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · rw [mul_zero]

lemma mem_cut (I : Ideal (Four K)) :
    p ∈ cut I n ↔ p.IsHomogeneous n ∧ p ∈ I := Iff.rfl

lemma cut_rank_le (I : Ideal (Four K)) (n : ℕ) :
    finrank K (cut I n) ≤ finrank K (piece K n) := by
  have := finite_piece K n
  exact Submodule.finrank_mono (show cut I n ≤ piece K n from inf_le_left)

lemma finite_cut (I : Ideal (Four K)) (n : ℕ) : Module.Finite K (cut I n) := by
  have := finite_piece K n
  exact Module.Finite.of_injective (Submodule.inclusion (show cut I n ≤ piece K n from inf_le_left))
    (Submodule.inclusion_injective _)

lemma cut_principal (hf : f.IsHomogeneous d) (hd : d ≤ n) :
    cut (Ideal.span {f}) n = (piece K (n-d)).map (LinearMap.mulLeft K f) := by
  ext p
  rw [mem_cut,Ideal.mem_span_singleton,Submodule.mem_map]
  constructor
  · rintro ⟨hp,r,h⟩
    refine ⟨_,homogeneousComponent_mem (n-d) r,?_⟩
    change f * homogeneousComponent (n-d) r = p
    rw [← projection hf hd,← h,homogeneousComponent_eq_self hp]
  · rintro ⟨r,hr,rfl⟩
    change (f*r).IsHomogeneous n ∧ f ∣ f*r
    exact ⟨Nat.add_sub_of_le hd ▸ hf.mul hr,dvd_mul_right _ _⟩

lemma rank_principal (hf : f.IsHomogeneous d) (hne : f ≠ 0) (hd : d ≤ n) :
    finrank K (cut (Ideal.span {f}) n) = finrank K (piece K (n-d)) := by
  rw [cut_principal hf hd]
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft K f) (mul_right_injective₀ hne) _).finrank_eq.symm

end DMM.Hilbert
