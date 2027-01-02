import DMM.JacobianRank
import DMM.JacobianPencil

/-! Linear dependence of all the Jacobian equations on the parameter t.
The base forms and the perturbations are integral. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

def shiftB : Z := coords.x^3 * fx coords

lemma Fx_hom : (fx coords).IsHomogeneous 5 := by
  apply degree_of_twice
  have e : fx (scaled (C 2) coords) = (C 2)^5 * fx coords :=
    congrArg Point.x (homogeneous 0 (C 2) coords)
  simpa [fx,scaled,coords,twiceX,map_ofNat] using e

theorem shiftB_hom : shiftB.IsHomogeneous 8 :=
  (isHomogeneous_X_pow 0 3).mul Fx_hom

def shiftMinor (f : Z) (i j : Fin 4) : Z :=
  pderiv i f * pderiv j shiftB - pderiv j f * pderiv i shiftB

theorem shiftMinor_hom {f : Z} {d : ℕ} (h : f.IsHomogeneous d) (i j : Fin 4) :
    (shiftMinor f i j).IsHomogeneous (d - 1 + 7) :=
  (h.pderiv.mul shiftB_hom.pderiv).sub (h.pderiv.mul shiftB_hom.pderiv)

abbrev EquationIndex := Option (Option (Fin 4 × Fin 4))

def jBase (f : Z) : EquationIndex → Z
  | none => f
  | some none => B0
  | some (some (i,j)) => minor f i j

def jShift (f : Z) : EquationIndex → Z
  | none => 0
  | some none => shiftB
  | some (some (i,j)) => shiftMinor f i j

def jDegree (d : ℕ) : EquationIndex → ℕ
  | none => d
  | some none => 8
  | some (some _) => d-1+7

lemma jBase_hom {f : Z} {d : ℕ} (hf : f.IsHomogeneous d) (a : EquationIndex) :
    (jBase f a).IsHomogeneous (jDegree d a) := by
  rcases a with _|(_|⟨i,j⟩)
  · exact hf
  · exact B0_hom
  · exact minor_hom hf i j

lemma jShift_hom {f : Z} {d : ℕ} (hf : f.IsHomogeneous d) (a : EquationIndex) :
    (jShift f a).IsHomogeneous (jDegree d a) := by
  rcases a with _|(_|⟨i,j⟩)
  · exact isHomogeneous_zero (Fin 4) ℤ d
  · exact shiftB_hom
  · exact shiftMinor_hom hf i j

variable {K : Type*} [Field K]

lemma reduce_shiftB (K : Type*) [Field K] :
    MvPolynomial.map (algebraMap ℤ K) shiftB = (X 0)^3 * fx (indets K) := by
  simp [shiftB,coords,fx,indets,point,map_ofNat]

lemma vary_B (t : K) :
    B (C t) (indets K) = MvPolynomial.map (algebraMap ℤ K) B0 +
      C t * MvPolynomial.map (algebraMap ℤ K) shiftB := by
  rw [reduce_B0,reduce_shiftB]
  simp only [B,zero_mul,add_zero,mul_assoc]
  rfl

lemma vary_B_at (t : K) (x : Fin 4 → K) :
    B t (point x) = aeval x B0 + t * aeval x shiftB := by
  rw [← eval_octic,vary_B]
  change MvPolynomial.eval x _ = _
  rw [map_add,map_mul,eval_C,eval_integral_form,eval_integral_form]

lemma vary_gradient (t : K) (x : Fin 4 → K) (j : Fin 4) :
    gradientAt x (B (C t) (indets K)) j =
      aeval x (pderiv j B0) + t * aeval x (pderiv j shiftB) := by
  rw [vary_B,gradientAt,map_add,pderiv_C_mul,pderiv_map,pderiv_map,
    map_add,map_mul,eval_C,eval_integral_form,eval_integral_form]

lemma vary_minor (t : K) (x : Fin 4 → K) (f : Z) (i j : Fin 4) :
    gradientAt x (MvPolynomial.map (algebraMap ℤ K) f) i *
      gradientAt x (B (C t) (indets K)) j -
    gradientAt x (MvPolynomial.map (algebraMap ℤ K) f) j *
      gradientAt x (B (C t) (indets K)) i =
    aeval x (minor f i j) + t * aeval x (shiftMinor f i j) := by
  rw [vary_gradient,vary_gradient]
  simp only [gradientAt,pderiv_map,eval_integral_form,minor,shiftMinor,map_sub,map_mul]
  ring

/-- Projective rank condition on a fiber of the linear system. -/
def GoodJacobian (f : Z) (t : K) : Prop :=
  ∀ x : Fin 4 → K, x ≠ 0 → aeval x f = 0 → B t (point x) = 0 →
    RankTwo x (MvPolynomial.map (algebraMap ℤ K) f) (B (C t) (indets K))

lemma bad_equations {f : Z} {t : K} (h : ¬ GoodJacobian f t) :
    ∃ x : Fin 4 → K, x ≠ 0 ∧ ∀ i, aeval x (jBase f i) + t * aeval x (jShift f i) = 0 := by
  unfold GoodJacobian RankTwo at h
  simp only [pair_minor_iff,vary_minor] at h
  push Not at h
  obtain ⟨x,hx,hf,hb,he⟩ := h
  refine ⟨x,hx,fun i => ?_⟩
  rcases i with _|(_|⟨i,j⟩)
  · simp [jBase,jShift,hf]
  · exact (vary_B_at t x).symm.trans hb
  · exact he i j

end DMM.Specialize
