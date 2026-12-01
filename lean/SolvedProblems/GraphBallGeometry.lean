module

public import SolvedProblems.GraphBallBumps
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
namespace GraphBallShattering
open Finset Set

def circle₁ (j : ℕ) : ℝ := (1-(j:ℝ)^2)/(1+(j:ℝ)^2)
def circle₂ (j : ℕ) : ℝ := 2*(j:ℝ)/(1+(j:ℝ)^2)

theorem circle_sq (i : ℕ) : circle₁ i ^ 2 + circle₂ i ^ 2 = 1 := by
  unfold circle₁ circle₂; field_simp [show (1:ℝ)+(i:ℝ)^2≠0 by positivity] <;> ring

theorem circle_inj {i j : ℕ} (x : circle₁ i = circle₁ j) (y : circle₂ i = circle₂ j) : i=j := by
  have inv (k : ℕ) : circle₂ k / (1+circle₁ k) = (k:ℝ) := by
    unfold circle₁ circle₂
    have d : (1:ℝ)+(k:ℝ)^2 ≠ 0 := by positivity
    have id : 1+(1-(k:ℝ)^2)/(1+(k:ℝ)^2)=2/(1+(k:ℝ)^2) := by field_simp; ring
    rw [id]; field_simp
  have H := inv i; rw [x,y,inv j] at H; exact_mod_cast H.symm

def U (j : ℕ) : Base := WithLp.toLp 2 ![circle₁ j,circle₂ j,0,0]
def V (j : ℕ) : Base := WithLp.toLp 2 ![0,0,circle₁ j,circle₂ j]

theorem U_inj : Function.Injective U := by
  intro i j eq
  exact circle_inj (congrArg (fun v : Base => v 0) eq) (congrArg (fun v : Base => v 1) eq)

theorem V_inj : Function.Injective V := by
  intro i j eq
  exact circle_inj (congrArg (fun v : Base => v 2) eq) (congrArg (fun v : Base => v 3) eq)

theorem norm_U (i : ℕ) : ‖U i‖=1 := by
  have H := EuclideanSpace.real_norm_sq_eq (U i)
  simp [U,Fin.sum_univ_succ] at H
  change ‖U i‖^2 = circle₁ i ^ 2 + circle₂ i ^ 2 at H
  nlinarith [circle_sq i,norm_nonneg (U i)]

theorem norm_V (j : ℕ) : ‖V j‖=1 := by
  have H := EuclideanSpace.real_norm_sq_eq (V j)
  simp [V,Fin.sum_univ_succ] at H
  change ‖V j‖^2 = circle₁ j ^ 2 + circle₂ j ^ 2 at H
  nlinarith [circle_sq j,norm_nonneg (V j)]

theorem axes_sq (r s : ℝ) (i j : ℕ) : ‖r • U i - s • V j‖^2 = r^2+s^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [U,V,PiLp.sub_apply,PiLp.smul_apply,Fin.sum_univ_succ]
  linear_combination r^2 * circle_sq i + s^2 * circle_sq j

def bits {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ := if i∈S then 1 else -1
def signs {n : ℕ} (S : Finset (Fin n)) : Out n := WithLp.toLp 2 (bits S)
def unit {n : ℕ} (i : Fin n) : Out n := WithLp.toLp 2 (fun j => if i=j then 1 else 0)
def ones (n : ℕ) : Out n := WithLp.toLp 2 (fun _ => 1)

theorem sign_sq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : bits S i ^2=1 := by
  unfold bits; split <;> norm_num

theorem probe_height {n : ℕ} (i : Fin n) (t e : ℝ) :
    ‖t • ones n + e • unit i‖^2 = n*t^2 + 2*t*e + e^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h (j : Fin n) : ((t • ones n + e • unit i) j)^2 =
      t^2 + (if i=j then 2*t*e+e^2 else 0) := by
    by_cases eq : i=j <;> simp [unit,ones,PiLp.add_apply,PiLp.smul_apply,eq] <;> ring
  simp_rw [h]; simp [sum_add_distrib,add_assoc]

theorem height_difference {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (t e : ℝ) :
    ‖(t • ones n + e • unit i) - (t • ones n + e • signs S)‖^2 =
      ((n:ℝ)+1)*e^2 - 2*e^2*bits S i := by
  rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,EuclideanSpace.real_norm_sq_eq]
  have h (j : Fin n) : ((unit i - signs S) j)^2 =
      1+(if i=j then 1-2*bits S i else 0) := by
    by_cases eq : i=j
    · subst j
      simp [unit,signs,PiLp.sub_apply]
      nlinarith [sign_sq S i]
    · simp [unit,signs,PiLp.sub_apply,eq,sign_sq]
  simp_rw [h]; simp [sum_add_distrib]; ring

theorem norm_ones (n : ℕ) : ‖ones n‖ = Real.sqrt n := by simp [EuclideanSpace.norm_eq,ones]
theorem norm_signs {n : ℕ} (S : Finset (Fin n)) : ‖signs S‖ = Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]; simp [signs,Real.norm_eq_abs,sq_abs,sign_sq]

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin 4 ⊕ Fin n)
def graphPoint {n} (f : Base → Out n) (x : Base) : Ambient n :=
  WithLp.toLp 2 (Sum.elim (fun i => x i) (fun j => f x j))

theorem graph_sq {n} (f : Base → Out n) (x : Base) :
    ‖graphPoint f x‖^2 = ‖x‖^2 + ‖f x‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,graphPoint,Fintype.sum_sum_type]

theorem graph_dist {n} (f : Base → Out n) (x y : Base) :
    dist (graphPoint f x) (graphPoint f y) ^ 2 = ‖x-y‖^2 + ‖f x-f y‖^2 := by
  rw [dist_eq_norm]; simp [EuclideanSpace.real_norm_sq_eq,graphPoint,Fintype.sum_sum_type,PiLp.sub_apply]

end GraphBallShattering
