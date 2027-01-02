import DMM.JacobianCharts
import DMM.TorsionComponent

/-! Homogeneity of the integral Jacobian equations. Checking rescaling by
the single scalar 2 suffices over ℤ, by comparison of the coefficients
of every monomial. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

def twiceX (i : Fin 4) : Z := C 2 * X i

lemma twice_monomial (d : Fin 4 →₀ ℕ) (r : ℤ) :
    aeval twiceX (monomial d r) = C (2^d.degree) * monomial d r := by
  rw [aeval_monomial,algebraMap_eq,monomial_eq,map_pow]
  simp only [twiceX,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply]
  ring

lemma twice_coeff (p : Z) (d : Fin 4 →₀ ℕ) :
    (aeval twiceX p).coeff d = 2^d.degree * p.coeff d := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum,coeff_sum]
  simp only [twice_monomial,coeff_C_mul,coeff_monomial,mul_ite,mul_zero,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h,mul_zero]

lemma degree_of_twice (p : Z) (n : ℕ)
    (hp : aeval twiceX p = (C 2)^n * p) : p.IsHomogeneous n := by
  intro d hd
  have e := twice_coeff p d
  rw [hp,← map_pow,coeff_C_mul] at e
  have v : d.degree = n := (pow_right_strictMono₀ (by norm_num : (1:ℤ) < 2)).injective
    (mul_right_cancel₀ hd e.symm)
  rw [Finsupp.degree_eq_weight_one] at v
  exact v

theorem Q_hom : Q.IsHomogeneous 2 := by
  apply degree_of_twice
  simp [Q,q,coords,twiceX]
  ring

set_option maxHeartbeats 1500000 in
theorem Fz_hom : Fz.IsHomogeneous 5 := by
  apply degree_of_twice
  have e : fz (scaled (C 2) coords) = (C 2)^5 * fz coords :=
    congrArg Point.z (homogeneous 0 (C 2) coords)
  simpa [Fz,fz,scaled,coords,twiceX,map_ofNat] using e

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem B0_hom : B0.IsHomogeneous 8 := by
  apply degree_of_twice
  have e := octic_homogeneous 0 (C 2) coords
  simp only [B,zero_mul,add_zero] at e
  simpa [B0,b0,scaled,coords,twiceX,map_ofNat] using e

theorem minor_hom {f : Z} {d : ℕ} (h : f.IsHomogeneous d) (i j : Fin 4) :
    (minor f i j).IsHomogeneous (d - 1 + 7) :=
  (h.pderiv.mul B0_hom.pderiv).sub (h.pderiv.mul B0_hom.pderiv)

theorem J_hom {f : Z} {d : ℕ} (h : f.IsHomogeneous d) :
    ∀ p ∈ J f, ∃ n, p.IsHomogeneous n := by
  rintro _ (rfl|rfl|⟨i,j,rfl⟩)
  · exact ⟨d,h⟩
  · exact ⟨8,B0_hom⟩
  · exact ⟨_,minor_hom h i j⟩

theorem JQ_hom : ∀ p ∈ J Q, ∃ d, p.IsHomogeneous d := J_hom Q_hom
theorem JFz_hom : ∀ p ∈ J Fz, ∃ d, p.IsHomogeneous d := J_hom Fz_hom

end DMM.Specialize
