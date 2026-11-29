module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace PatternGrid

open Polynomial Matrix Finset
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Integer interpolation still works after quotienting the complex coordinate ring
by an arbitrary (possibly nonprime) ideal: differences of distinct integers are units. -/
theorem grid_roots (r : ℕ) (P : R[X]) (deg : P.natDegree ≤ r)
    (roots : ∀ j : Fin (r+1), P.eval ((j:ℕ):R) = 0) : P = 0 := by
  nontriviality R
  induction r generalizing P with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)]
    have z := roots 0
    simpa [coeff_zero_eq_eval_zero] using z
  | succ r ih =>
    obtain ⟨Q,eq⟩ := Polynomial.dvd_iff_isRoot.mpr (roots (Fin.last (r+1)))
    by_cases z : Q = 0
    · simp [eq,z]
    suffices Q = 0 by simp [eq,this]
    apply ih
    · rw [eq, (monic_X_sub_C _).natDegree_mul' z,natDegree_X_sub_C] at deg
      omega
    · intro j
      have hj := roots j.castSucc
      rw [eq] at hj
      simp only [eval_mul,eval_sub,eval_X,eval_C,Fin.val_castSucc,Fin.val_last] at hj
      have ne : ((j:ℕ):ℚ) - ((r+1:ℕ):ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast j.isLt.ne)
      have un := (isUnit_iff_ne_zero.mpr ne).map (algebraMap ℚ R)
      have q : IsUnit (((j:ℕ):R)-((r+1:ℕ):R)) := by simpa using un
      exact q.mul_right_eq_zero.mp hj

abbrev Square (r : ℕ) (T : Type*) := Matrix (Fin r) (Fin r) T

theorem pencil (r : ℕ) (A B : Square r R)
    (zero : ∀ j : Fin (r+1), ((((j:ℕ):R) • A) + B).det = 0) (x : R) :
    (x • A + B).det = 0 := by
  let M : Square r R[X] := (X : R[X]) • A.map C + B.map C
  have ev (t : R) : M.det.eval t = (t • A + B).det := by
    change (evalRingHom t) M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M,Matrix.map_apply,smul_eq_mul]; ring
  have h := grid_roots r M.det (by simpa [M] using natDegree_det_X_add_C_le A B)
    (fun j => (ev _).trans (zero j))
  rw [← ev,h,eval_zero]

def mix {E : Type*} [AddCommMonoid E] [Module ℚ E] {e : ℕ}
    (U : Fin e → E) (t : Fin e → ℚ) : E := ∑ i, t i • U i

theorem mix_succ {E : Type*} [AddCommMonoid E] [Module ℚ E] {e : ℕ}
    (U : Fin (e+1) → E) (t : Fin (e+1) → ℚ) :
    mix U t = t 0 • U 0 + mix (U ∘ Fin.succ) (t ∘ Fin.succ) :=
  Fin.sum_univ_succ _

/-- The determinant vanishes on the entire rational coefficient space once it
vanishes on the finite tensor grid. No reducedness of R is required. -/
theorem grid (r e : ℕ) (U : Fin e → Square r R) (B : Square r R)
    (test : ∀ t : Fin e → Fin (r+1), (mix U (fun i => ((t i:ℕ):ℚ)) + B).det = 0)
    (x : Fin e → ℚ) : (mix U x + B).det = 0 := by
  induction e generalizing B with
  | zero => simpa [mix] using test (fun i => Fin.elim0 i)
  | succ e ih =>
    let V := U ∘ Fin.succ
    let D := mix V (x ∘ Fin.succ) + B
    have h (j : Fin (r+1)) : ((((j:ℕ):R) • U 0) + D).det = 0 := by
      have small (t : Fin e → Fin (r+1)) :
          (mix V (fun i => ((t i:ℕ):ℚ)) + (((j:ℕ):ℚ) • U 0 + B)).det = 0 := by
        have g := test (Fin.cons j t)
        rw [mix_succ] at g
        simpa [V,Function.comp_def,add_left_comm,add_comm,add_assoc] using g
      have g := ih V (((j:ℕ):ℚ) • U 0 + B) small (x ∘ Fin.succ)
      convert g using 2
      ext i l
      simp [D,Algebra.smul_def,Matrix.smul_apply,add_left_comm,add_comm,add_assoc]
    have g := pencil r (U 0) D h (algebraMap ℚ R (x 0))
    rw [mix_succ]
    simpa [D,V,IsScalarTower.algebraMap_smul,add_assoc] using g

theorem grid_mem (I : Ideal R) (r e : ℕ) (U : Fin e → Square r R)
    (test : ∀ t : Fin e → Fin (r+1), (mix U (fun i => ((t i:ℕ):ℚ))).det ∈ I)
    (x : Fin e → ℚ) : (mix U x).det ∈ I := by
  let g := Ideal.Quotient.mkₐ ℚ I
  let V : Fin e → Square r (R ⧸ I) := fun i => (U i).map g
  have val (t : Fin e → ℚ) : g (mix U t).det = (mix V t).det := by
    rw [AlgHom.map_det]; congr 1
    ext i j
    simp [mix,V,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change g (mix U x).det = 0
  rw [val]
  simpa using grid r e V 0 (fun t => by
    rw [add_zero,← val]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (test t)) x

end
end PatternGrid
