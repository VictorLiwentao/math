import DMM.Pencil
import DMM.BaseFree

/-! Zariski openness for the actual one-parameter quintic family.
The exceptional parameters are algebraic over the rationals. -/
noncomputable section
namespace DMM.Variation
open MvPolynomial
variable {σ : Type*}

abbrev R := MvPolynomial (Fin 4) ℚ
def scaleVars (i : σ) : MvPolynomial σ ℚ := C 2 * X i

lemma scale_monomial (d : σ →₀ ℕ) (r : ℚ) :
    aeval scaleVars (monomial d r) = C (2^d.degree) * monomial d r := by
  rw [aeval_monomial,algebraMap_eq,monomial_eq,map_pow]
  simp only [scaleVars,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply]
  ring

lemma scale_coeff (p : MvPolynomial σ ℚ) (d : σ →₀ ℕ) :
    (aeval scaleVars p).coeff d = 2^d.degree * p.coeff d := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum,coeff_sum]
  simp only [scale_monomial,coeff_C_mul,coeff_monomial,mul_ite,mul_zero,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h,mul_zero]

lemma degree_five (p : MvPolynomial σ ℚ)
    (hp : aeval scaleVars p = (C 2)^5 * p) : p.IsHomogeneous 5 := by
  intro d hd
  have e := scale_coeff p d
  rw [hp,← map_pow,coeff_C_mul] at e
  have v : d.degree = 5 := (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective
    (mul_right_cancel₀ hd e.symm)
  rw [Finsupp.degree_eq_weight_one] at v
  exact v

def ind : Point R := ⟨X 0,X 1,X 2,X 3⟩
def forms : Fin 4 → R := ![fx ind,fy ind,fz ind,fw ind]
def delta : R := q ind * ind.x^3

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1500000 in
lemma forms_eval (x : Fin 4 → K) (i : Fin 4) :
    aeval x (forms i) = coneMap 0 x i := by
  fin_cases i <;> simp [forms,ind,coneMap,point,vector,F,fx,fy,fz,fw]

lemma delta_eval (x : Fin 4 → K) :
    aeval x delta = q (point x) * x 0 ^ 3 := by
  simp [delta,ind,point,q]

set_option maxHeartbeats 2200000 in
lemma forms_deg (i : Fin 4) : (forms i).IsHomogeneous 5 := by
  apply degree_five
  have e := homogeneous (0:R) (C 2) ind
  simp only [F,scaled,ind,zero_mul,add_zero,Point.mk.injEq] at e
  fin_cases i
  · simpa [forms,fx,ind,scaleVars] using e.1
  · simpa [forms,fy,ind,scaleVars] using e.2.1
  · simpa [forms,fz,ind,scaleVars] using e.2.2.1
  · simpa [forms,fw,ind,scaleVars] using e.2.2.2

lemma delta_deg : delta.IsHomogeneous 5 := by
  apply degree_five
  simp [delta,ind,q,scaleVars]
  ring

lemma good_at_zero (x : Fin 4 → K) (h : ∀ j, aeval x (forms j) = 0) : x = 0 := by
  by_contra hn
  apply basefree_zero K _ hn
  funext j
  exact (forms_eval x j).symm.trans (h j)

end DMM.Variation

namespace DMM
open Variation MvPolynomial
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Every exceptional parameter has negative reciprocal among the roots
of a single nonzero rational polynomial. -/
theorem exceptional_polynomial (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ ∀ t : K, ¬ BaseFree t →
      Polynomial.aeval (-t⁻¹) p = 0 := by
  obtain ⟨p,hp,hh⟩ := Pencil.ratio_bound K forms forms_deg good_at_zero delta delta_deg 3
  refine ⟨p,hp,fun t ht => ?_⟩
  have ht' : t ≠ 0 := by rintro rfl; exact ht (basefree_zero K)
  unfold BaseFree at ht
  push Not at ht
  obtain ⟨x,hx,he⟩ := ht
  have e : F t (point x) = ⟨0,0,0,0⟩ :=
    (point_cone t x).symm.trans (congrArg point he)
  simp only [F,Point.mk.injEq] at e
  have hz : ∀ j : Fin 4, j ≠ 3 → aeval x (forms j) = 0 := by
    intro j hj
    rw [forms_eval]
    fin_cases j
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    · exact (hj rfl).elim
  have hn : aeval x (forms 3) ≠ 0 := by
    intro hb
    apply hx (good_at_zero x _)
    intro j
    by_cases h : j = 3
    · rwa [h]
    · exact hz j h
  have eq : aeval x (forms 3) + t * aeval x delta = 0 := by
    rw [forms_eval,delta_eval]
    change (fw (point x) + 0 * _ * _) + t * (q (point x) * (point x).x ^ 3) = 0
    rw [zero_mul,zero_mul,add_zero,← mul_assoc]
    exact e.2.2.2
  have heq : aeval x delta / aeval x (forms 3) = -t⁻¹ := by
    rw [div_eq_iff hn]
    apply mul_left_cancel₀ ht'
    rw [← mul_assoc,mul_neg,mul_inv_cancel₀ ht',neg_mul,one_mul]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)
  rw [← heq]
  exact hh x hx hz

theorem finite_base_locus_parameters (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    {t : K | ¬ BaseFree t}.Finite := by
  obtain ⟨p,hp,h⟩ := exceptional_polynomial K
  apply Set.Finite.of_injOn (f := fun t : K => -t⁻¹) _ _ (p.rootSet_finite K)
  · exact fun t ht => Polynomial.mem_rootSet.mpr ⟨hp,h t ht⟩
  · intro t _ u _ e
    simpa using e

theorem basefree_transcendental {t : K} (ht : Transcendental ℚ t) : BaseFree t := by
  by_contra hf
  obtain ⟨p,hp,h⟩ := exceptional_polynomial K
  have ha : IsAlgebraic ℚ (-t⁻¹) := ⟨p,hp,h t hf⟩
  exact ht (by simpa using ha.neg.inv)
end DMM
