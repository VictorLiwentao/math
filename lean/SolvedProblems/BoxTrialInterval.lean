module

public import SolvedProblems.BoxFaceMagnitudeProfile
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
namespace BoxTrial
open MeasureTheory Real Set Filter Topology BoxFaceMagnitude
open Polynomial

/-- The ordinary derivatives on an exterior ray, in increasing order. -/
def tail : ℕ → ℝ → ℝ
  | 0 => profile
  | 1 => first
  | 2 => second
  | 3 => third
  | _ + 4 => 0

def tailPoly : ℕ → ℝ[X]
  | 0 => 1 + X + C (1/2) * X^2
  | 1 => C (-1/2) * X^2
  | 2 => C (1/2) * X^2 - X
  | 3 => C (-1/2) * X^2 + C 2 * X - 1
  | _ + 4 => 0

theorem tail_eq (j : ℕ) (x : ℝ) : tail j x = (tailPoly j).eval x * exp (-x) := by
  rcases j with _|_|_|_|j <;> simp [tail,tailPoly,profile,first,second,third] <;> ring

theorem tail_cont (j : ℕ) : Continuous (tail j) := by
  simp_rw [funext (tail_eq j)];fun_prop

theorem polynomial_exp_integrable (P : ℝ[X]) {c : ℝ} (hc : 0<c) :
    IntegrableOn (fun x : ℝ => P.eval x * exp (-c*x)) (Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [eval_add,add_mul];exact (show Integrable _ _ from hp).fun_add hq
  | monomial n r =>
    have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(n:ℝ)) (p:=1) (by exact_mod_cast (show (-1:ℤ)<(n:ℤ) by omega) : -1<(n:ℝ)) zero_lt_one hc
    simpa [mul_assoc,IntegrableOn] using h.const_mul r

theorem tail_integrable (j : ℕ) : IntegrableOn (tail j) (Ioi 0) := by
  simpa [funext (tail_eq j)] using polynomial_exp_integrable (tailPoly j) zero_lt_one

theorem tail_square_integrable (j : ℕ) : IntegrableOn (fun x => (tail j x)^2) (Ioi 0) := by
  have h:=polynomial_exp_integrable ((tailPoly j)^2) (by norm_num : (0:ℝ)<2)
  convert h using 1
  funext x
  rw [tail_eq,mul_pow,←exp_nat_mul,eval_pow]
  congr 2 <;> push_cast <;> ring

def tailEnergy (j : ℕ) := ∫ x in Ioi (0:ℝ), (tail j x)^2

theorem total_tail_energy : ∑ j∈Finset.range 4,((3:ℕ).choose j:ℝ)*tailEnergy j=3 := by
  have hi (j : ℕ) := tail_square_integrable j
  have eq:= profile_energy
  unfold cost at eq
  change (∫ x in Ioi (0:ℝ),tail 0 x^2+3*tail 1 x^2+3*tail 2 x^2+tail 3 x^2)=3 at eq
  rw [integral_add (((hi 0).fun_add ((hi 1).const_mul 3)).fun_add ((hi 2).const_mul 3)) (hi 3),
    integral_add ((hi 0).fun_add ((hi 1).const_mul 3)) ((hi 2).const_mul 3),
    integral_add (hi 0) ((hi 1).const_mul 3),integral_const_mul,integral_const_mul] at eq
  simpa [Finset.sum_range_succ,tailEnergy] using eq

/-- A constant on the interval glued to independent left and right exterior fields. -/
def glue (a b : ℝ) (f g : ℝ→ℝ) (c x : ℝ) :=
  if x<a then f (a-x) else if b<x then g (x-b) else c

theorem glue_integral {a b : ℝ} (hab : a≤b) {f g : ℝ→ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (c : ℝ) :
    Integrable (glue a b f g c) ∧
    (∫ x,glue a b f g c x)=(∫ x in Ioi 0,f x)+(∫ x in Ioi 0,g x)+(b-a)*c := by
  let F:ℝ→ℝ:=(Ioi 0).indicator f
  let G:ℝ→ℝ:=(Ioi 0).indicator g
  let H:ℝ→ℝ:=(Icc a b).indicator (fun _=>c)
  have form : glue a b f g c = (fun x=>F (a-x)+G (x-b)+H x) := by
    funext x
    by_cases l : x<a
    · simp [glue,F,G,H,l,not_lt.mpr (l.le.trans hab),Set.indicator_of_mem,sub_pos.mpr l,
        not_lt.mpr l.le,not_lt.mpr (l.le.trans hab),not_le.mpr l]
    · by_cases r : b<x
      · simp [glue,F,G,H,l,r,sub_pos.mpr r,not_le.mpr r]
      · simp [glue,F,G,H,l,r,le_of_not_gt l,le_of_not_gt r]
  have il : Integrable F := hf.integrable_indicator measurableSet_Ioi
  have ir : Integrable G := hg.integrable_indicator measurableSet_Ioi
  have im : Integrable H := (integrableOn_const (hs:=measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have il' : Integrable (fun x=>F (a-x)) := il.comp_sub_left a
  have ir' : Integrable (fun x=>G (x-b)) := ir.comp_sub_right b
  rw [form]
  refine ⟨(il'.fun_add ir').add im,?_⟩
  rw [integral_add (il'.fun_add ir') im,integral_add il' ir',integral_sub_left_eq_self,integral_sub_right_eq_self]
  simp [F,G,H,integral_indicator,measurableSet_Ioi,measurableSet_Icc,Real.volume_real_Icc_of_le hab]

/-- The plateau trial and its weak derivatives. Odd derivatives change sign on the left ray. -/
def plateau (a b : ℝ) (j : ℕ) :=
  glue a b (fun x=>(-1:ℝ)^j*tail j x) (tail j) (if j=0 then 1 else 0)

theorem plateau_integrable {a b : ℝ} (h : a≤b) (j : ℕ) : Integrable (plateau a b j) :=
  (glue_integral h ((tail_integrable j).const_mul _) (tail_integrable j) _).1

theorem plateau_square {a b : ℝ} (h : a≤b) (j : ℕ) :
    Integrable (fun x=>plateau a b j x^2) ∧
    (∫ x,plateau a b j x^2)=(if j=0 then b-a else 0)+2*tailEnergy j := by
  have form : (fun x=>plateau a b j x^2) = glue a b (fun x=>tail j x^2) (fun x=>tail j x^2) (if j=0 then 1 else 0) := by
    funext x
    unfold plateau glue
    have sign : ((-1:ℝ)^j)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
    split_ifs <;> simp [mul_pow,sign]
  rw [form]
  obtain ⟨hi,eq⟩:=glue_integral h (tail_square_integrable j) (tail_square_integrable j) (if j=0 then 1 else 0)
  refine ⟨hi,?_⟩
  rw [eq];split_ifs <;> unfold tailEnergy <;> ring
end BoxTrial
