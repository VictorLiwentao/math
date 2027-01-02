import DMM.Jacobian
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! The rank condition uses the gradients of the two equations over the
field of interest. The Jacobian rows are independent if and only if one
two-column minor is nonzero. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

variable {K : Type*} [Field K]

def gradientAt (x : Fin 4 → K) (f : Four K) : Fin 4 → K :=
  fun i => MvPolynomial.eval x (pderiv i f)

def RankTwo (x : Fin 4 → K) (f g : Four K) : Prop :=
  LinearIndependent K ![gradientAt x f, gradientAt x g]

lemma pair_minor_iff (v w : Fin 4 → K) :
    LinearIndependent K ![v,w] ↔ ∃ i j, v i * w j - v j * w i ≠ 0 := by
  rw [linearIndependent_fin2]
  change (w ≠ 0 ∧ ∀ a : K, a • w ≠ v) ↔ _
  constructor
  · rintro ⟨hw,h⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    change w j ≠ 0 at hj
    by_contra! bad
    apply h (v j / w j)
    funext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hj]
    exact (sub_eq_zero.mp (bad i j)).symm
  · rintro ⟨i,j,hij⟩
    constructor
    · intro h
      simp [h] at hij
    · rintro a rfl
      apply hij
      simp only [Pi.smul_apply,smul_eq_mul]
      ring

lemma eval_integral_form (x : Fin 4 → K) (f : Z) :
    MvPolynomial.eval x (MvPolynomial.map (algebraMap ℤ K) f) = aeval x f :=
  eval_map _ _ _

lemma lifted_minor (x : Fin 4 → K) (f : Z) (i j : Fin 4) :
    aeval x (minor f i j) =
    gradientAt x (MvPolynomial.map (algebraMap ℤ K) f) i *
      gradientAt x (MvPolynomial.map (algebraMap ℤ K) B0) j -
    gradientAt x (MvPolynomial.map (algebraMap ℤ K) f) j *
      gradientAt x (MvPolynomial.map (algebraMap ℤ K) B0) i := by
  simp only [minor,map_sub,map_mul,gradientAt,pderiv_map,eval_integral_form]

theorem noPoint_iff_rank (f : Z) (K : Type*) [Field K] :
    NoPoint (J f) K ↔ ∀ x : Fin 4 → K, x ≠ 0 → aeval x f = 0 → aeval x B0 = 0 →
      RankTwo x (MvPolynomial.map (algebraMap ℤ K) f) (MvPolynomial.map (algebraMap ℤ K) B0) := by
  constructor
  · intro hn x hx hf hb
    apply (pair_minor_iff _ _).mpr
    by_contra! h
    apply hn x hx
    rintro _ (rfl|rfl|⟨i,j,rfl⟩)
    · exact hf
    · exact hb
    · rw [lifted_minor]
      exact h i j
  · intro h x hx hz
    have r := h x hx (hz f (Or.inl rfl)) (hz B0 (Or.inr (Or.inl rfl)))
    obtain ⟨i,j,he⟩ := (pair_minor_iff _ _).mp r
    apply he
    rw [← lifted_minor]
    exact hz _ (Or.inr (Or.inr ⟨i,j,rfl⟩))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
lemma reduce_B0 (K : Type*) [Field K] :
    MvPolynomial.map (algebraMap ℤ K) B0 = B 0 (indets K) := by
  simp [B0,B,b0,indets,point,coords,map_ofNat]

lemma reduce_Q (K : Type*) [Field K] :
    MvPolynomial.map (algebraMap ℤ K) Q = q (indets K) := by
  simp [Q,q,indets,point,coords]

set_option maxHeartbeats 1000000 in
lemma reduce_Fz (K : Type*) [Field K] :
    MvPolynomial.map (algebraMap ℤ K) Fz = fz (indets K) := by
  simp [Fz,fz,indets,point,coords,map_ofNat]

lemma aeval_B0 (x : Fin 4 → K) : aeval x B0 = B 0 (point x) := by
  rw [← eval_integral_form,reduce_B0,← map_zero (C : K →+* Four K)]
  exact eval_octic 0 x

lemma aeval_Q (x : Fin 4 → K) : aeval x Q = q (point x) := by
  simp [Q,q,coords,point]

lemma aeval_Fz (x : Fin 4 → K) : aeval x Fz = fz (point x) := by
  rw [← eval_integral_form,reduce_Fz]
  exact eval_third x

theorem JQ_iff_rank (K : Type*) [Field K] :
    NoPoint (J Q) K ↔ ∀ x : Fin 4 → K, x ≠ 0 → q (point x) = 0 → B 0 (point x) = 0 →
      RankTwo x (q (indets K)) (B 0 (indets K)) := by
  simp only [noPoint_iff_rank,aeval_Q,aeval_B0,reduce_Q,reduce_B0]

theorem JFz_iff_rank (K : Type*) [Field K] :
    NoPoint (J Fz) K ↔ ∀ x : Fin 4 → K, x ≠ 0 → onCurve 0 (point x) →
      RankTwo x (fz (indets K)) (B 0 (indets K)) := by
  rw [noPoint_iff_rank]
  simp only [aeval_Fz,aeval_B0,reduce_Fz,reduce_B0,onCurve]
  exact ⟨fun h x hx e => h x hx e.2 e.1,fun h x hx f b => h x hx ⟨b,f⟩⟩

end DMM.Specialize
