module
public import SolvedProblems.KazhdanLusztigStalk

/-! The coefficients of a homogeneous element in the polynomial stalk
basis are themselves homogeneous, with the expected degree shift. -/
@[expose] public section
noncomputable section
namespace KLMasks.Stalk
open Submodule
open scoped Classical
variable {S W T : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (X₀ : S → T) {n : ℕ}
local notation "R" => MvPolynomial T ℝ
local notation "ρ" => rootPolynomial cs X₀

open MvPolynomial Module

def part (d j : ℕ) (P : R) : R :=
  if j ≤ d then homogeneousComponent (d-j) P else 0

theorem part_mul (d j : ℕ) (P Q : R) (hq : Q.IsHomogeneous j) :
    part d j P * Q = homogeneousComponent d (P * Q) := by
  induction P using MvPolynomial.induction_on' with
  | add P P' h h' =>
    unfold part at *
    split_ifs at * with hle
    · rw [map_add,add_mul,h,h',←map_add,add_mul]
    rw [add_mul,map_add,←h,←h',zero_mul,add_zero]
  | monomial e c =>
    have hm := isHomogeneous_monomial (σ := T) (d := e) c rfl
    rw [part,homogeneousComponent_of_mem (hm.mul hq)]
    split
    · rw [homogeneousComponent_of_mem hm]
      split_ifs <;> first | rfl | exact zero_mul _ | omega
    split_ifs <;> first | exact zero_mul _ | omega

variable (v : Fin n → S) (u : W) (hin : Function.Injective X₀)
local notation "B" => basis cs X₀ v u hin

theorem expand (F : stalk cs X₀ v u) (f : Fiber cs v u) :
    (∑ a : Fiber cs v u, ((B).repr F) a * downColumn cs X₀ v a f) = F.val f := by
  have h := congrArg (fun G : stalk cs X₀ v u => G.val f) ((B).sum_repr F)
  simpa only [coe_sum,Finset.sum_apply,coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    basis_apply] using h

theorem coord_part (F : stalk cs X₀ v u) (d : ℕ) (hF : ∀ f, (F.val f).IsHomogeneous d)
    (a : Fiber cs v u) :
    ((B).repr F) a = part d (degree cs v a) (((B).repr F) a) := by
  let c := fun i : Fiber cs v u => part d (degree cs v i) (((B).repr F) i)
  have he : F = (B).equivFun.symm c := by
    apply Subtype.ext
    funext f
    rw [Basis.equivFun_symm_apply]
    simp only [coe_sum,Finset.sum_apply,coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,basis_apply,c]
    simp_rw [fun i : Fiber cs v u => part_mul d _ _ _ (column_homogeneous cs X₀ v i f)]
    rw [← map_sum,expand,homogeneousComponent_eq_self (hF f)]
  have h := congrArg (B).equivFun he
  rw [LinearEquiv.apply_symm_apply,Basis.equivFun_apply] at h
  exact congrFun h a

theorem coord_above (F : stalk cs X₀ v u) (d : ℕ) (hF : ∀ f, (F.val f).IsHomogeneous d)
    (a : Fiber cs v u) (ha : d < degree cs v a) : ((B).repr F) a = 0 := by
  rw [coord_part cs X₀ v u hin F d hF a,part,ite_eq_right (not_le.mpr ha)]

theorem coord_same (F : stalk cs X₀ v u) (d : ℕ) (hF : ∀ f, (F.val f).IsHomogeneous d)
    (a : Fiber cs v u) (ha : degree cs v a = d) :
    eval (fun _ => (1:ℝ)) (((B).repr F) a) = constantCoeff (((B).repr F) a) := by
  have e := coord_part cs X₀ v u hin F d hF a
  rw [part,ha,ite_eq_left le_rfl,Nat.sub_self,homogeneousComponent_zero] at e
  rw [e,eval_C,constantCoeff_C]

theorem coord_below (F : stalk cs X₀ v u) (d : ℕ) (hF : ∀ f, (F.val f).IsHomogeneous d)
    (a : Fiber cs v u) (ha : degree cs v a < d) : constantCoeff (((B).repr F) a) = 0 := by
  rw [coord_part cs X₀ v u hin F d hF a,part,ite_eq_left ha.le,constantCoeff_eq,
    coeff_homogeneousComponent,ite_eq_right (by simp; omega)]

end KLMasks.Stalk
