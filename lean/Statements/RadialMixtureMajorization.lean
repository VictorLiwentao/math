module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

section
namespace RadialMixture
open Finset
variable {ι : Type*} [DecidableEq ι]

def cube (c : Finset ι → ℝ) (S : Finset ι) (p : ι → ℝ) :=
  ∑ T ∈ S.powerset, c T * ∏ i ∈ T, p i

theorem cube_nonneg (S : Finset ι) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (c : Finset ι → ℝ) (h : ∀ A ⊆ S, 0 ≤ ∑ T ∈ A.powerset, c T) : 0 ≤ cube c S p := by
  induction S using Finset.induction_on generalizing c with
  | empty => simpa [cube] using h ∅ (by simp)
  | @insert i S hi ih =>
    have ha := ih c (fun A hA => h A (hA.trans (subset_insert ..)))
    let v (T : Finset ι) := c T + c (insert i T)
    have hb : 0 ≤ cube v S p := by
      apply ih
      intro A hA
      simpa only [v,sum_add_distrib,sum_powerset_insert (fun ha => hi (hA ha))] using
        h (insert i A) (insert_subset_insert i hA)
    have identity : cube c (insert i S) p = (1-p i)*cube c S p + p i*cube v S p := by
      unfold cube
      rw [sum_powerset_insert hi]
      simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro T hT
      have hiT : i∉T := fun hr => hi (mem_powerset.mp hT hr)
      rw [prod_insert hiT]
      dsimp [v]
      ring
    rw [identity]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp i).2) ha) (mul_nonneg (hp i).1 hb)

def Supermodular (H : Finset ι → ℝ) :=
  ∀ A i j, i≠j → i∉A → j∉A →
    0 ≤ H (insert i (insert j A)) - H (insert i A) - H (insert j A) + H A

theorem mixed_sum (c H : Finset ι → ℝ) (hc : ∀ A, H A = ∑ T ∈ A.powerset, c T)
    {A : Finset ι} {i j : ι} (hne : i≠j) (hi : i∉A) (hj : j∉A) :
    ∑ T ∈ A.powerset, c (insert i (insert j T)) =
      H (insert i (insert j A)) - H (insert i A) - H (insert j A) + H A := by
  simp only [hc, sum_powerset_insert (show i ∉ insert j A by simp [hne,hi]),sum_powerset_insert hi,
    sum_powerset_insert hj]
  ring

theorem mixed_cube_nonneg (H c : Finset ι → ℝ) (hc : ∀ A, H A = ∑ T ∈ A.powerset, c T)
    (hH : Supermodular H) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {S : Finset ι} {i j : ι} (hne : i≠j) (hi : i∉S) (hj : j∉S) :
    0 ≤ cube (fun T => c (insert i (insert j T))) S p := by
  apply cube_nonneg _ _ hp
  intro A hA
  have ha : i∉A := fun k => hi (hA k)
  have hb : j∉A := fun k => hj (hA k)
  rw [mixed_sum c H hc hne ha hb]
  exact hH A i j hne ha hb

noncomputable def coefficient (H : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  H S - ∑ t ∈ S.ssubsets.attach, coefficient H t.val
termination_by S.card
decreasing_by exact Finset.card_lt_card (Finset.mem_ssubsets.mp t.property)

theorem expand_coefficients (H : Finset ι → ℝ) (S : Finset ι) :
    H S = ∑ T ∈ S.powerset, coefficient H T := by
  have hs := Finset.sum_erase_add _ (coefficient H) (Finset.mem_powerset.mpr (Subset.rfl : S ⊆ S))
  change ∑ T ∈ S.ssubsets, coefficient H T + coefficient H S = _ at hs
  rw [← hs,coefficient.eq_def H S,Finset.sum_attach]
  ring

theorem hinge_supermodular (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (b : ℝ) :
    Supermodular (fun A => max ((∑ i ∈ A, w i)-b) 0) := by
  intro A i j hne hi hj
  have hnew : i∉insert j A := by simp [hne,hi]
  simp only [sum_insert hnew,sum_insert hi,sum_insert hj]
  have hwi := hw i
  have hwj := hw j
  simp only [max_def] <;> split_ifs <;> linarith

end RadialMixture
end

section
namespace RadialMixture
open Finset Real MeasureTheory
open scoped InnerProductSpace
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def weight (k r : ℝ) (p z : E) := exp (k*(‖z-p‖^2-r^2))
def mass (k : ℝ) (r : ι → ℝ) (p : ι → E) (S : Finset ι) (z : E) := ∑ j ∈ S, weight k (r j) (p j) z

theorem weight_pos (k r : ℝ) (p z : E) : 0 < weight k r p z := exp_pos _
theorem weight_le_mass (k : ℝ) (r : ι → ℝ) (p : ι → E) {S : Finset ι} {i : ι} (hi : i∈S) (z : E) :
    weight k (r i) (p i) z ≤ mass k r p S z :=
  single_le_sum (fun j _ => (weight_pos ..).le) hi

theorem hasDerivAt_shift_weight (k r t : ℝ) (w : E) {a b : ℝ → E} {v v' : E}
    (ha : HasDerivAt a v t) (hb : HasDerivAt b v' t) :
    HasDerivAt (fun s => weight k r (b s) (w+a s))
      (2*k*weight k r (b t) (w+a t)*⟪w+a t-b t,v-v'⟫_ℝ) t := by
  have h := ((((ha.const_add w).sub hb).norm_sq.sub_const (r^2)).const_mul k).exp
  convert h using 1 <;> dsimp [weight] <;> ring

def summand (k : ℝ) (r : ι → ℝ) (p : ι → E) (S : Finset ι) (i : ι) (z : E) :=
  weight k (r i) (p i) z * exp (-mass k r p S z)

def summandDeriv (k : ℝ) (r : ι → ℝ) (p v : ι → E) (S : Finset ι) (i : ι) (z : E) :=
  ∑ j ∈ S, -2*k*weight k (r i) (p i) z*weight k (r j) (p j) z *
    exp (-mass k r p S z) * ⟪z-p j,v i-v j⟫_ℝ

theorem shifted_deriv (k t : ℝ) (r : ι → ℝ) (p : ℝ → ι → E) (v : ι → E)
    (S : Finset ι) (i : ι) (w : E) (hp : ∀ j, HasDerivAt (fun s => p s j) (v j) t) :
    HasDerivAt (fun s => summand k r (p s) S i (w+p s i))
      (summandDeriv k r (p t) v S i (w+p t i)) t := by
  let z := w+p t i
  have h := (HasDerivAt.fun_sum (u:=S) (fun j _ => hasDerivAt_shift_weight k (r j) t w (hp i) (hp j))).neg.exp
  have Eq (s : ℝ) : weight k (r i) (p s i) (w+p s i) = exp (k*(‖w‖^2-(r i)^2)) := by simp [weight]
  simp only [summand,Eq]
  apply (h.const_mul _).congr_deriv
  simp only [summandDeriv,mass,Eq,Pi.neg_apply,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem pair_inner (z a b v w : E) : ⟪z-b,v-w⟫_ℝ+⟪z-a,w-v⟫_ℝ = ⟪a-b,v-w⟫_ℝ := by
  simp only [inner_sub_left,inner_sub_right]
  ring

end RadialMixture
end

section
namespace RadialMixture
open Finset Real MeasureTheory
open scoped InnerProductSpace
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exp_three_bound {A : ℝ} (hA : 0 ≤ A) : A^3 * exp (-A) ≤ 27 := by
  have h := Real.add_one_le_exp (A/3)
  have cub := pow_le_pow_left₀ (by positivity : 0 ≤ A/3) (show A/3 ≤ exp (A/3) by linarith) 3
  rw [← Real.exp_nat_mul] at cub
  push_cast at cub
  rw [show (3:ℝ)*(A/3)=A by ring] at cub
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith
theorem exp_two_bound {A : ℝ} (hA : 0 ≤ A) : A^2 * exp (-A) ≤ 4 := by
  have h := Real.add_one_le_exp (A/2)
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ A/2) (show A/2 ≤ exp (A/2) by linarith) 2
  rw [← Real.exp_nat_mul] at sq
  push_cast at sq
  rw [show (2:ℝ)*(A/2)=A by ring] at sq
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem pair_weight_bound (k : ℝ) (r : ι → ℝ) (p : ι → E) (S : Finset ι) {i j : ι}
    (hi : i∈S) (hj : j∈S) (z : E) :
    weight k (r i) (p i) z * weight k (r j) (p j) z * exp (-mass k r p S z) ≤
      27 * exp (k*(r i)^2) * exp (-k*‖z-p i‖^2) := by
  let A := mass k r p S z
  let a := weight k (r i) (p i) z
  let b := weight k (r j) (p j) z
  have ha : 0<a := weight_pos ..
  have hb : 0<b := weight_pos ..
  have haA : a≤A := weight_le_mass _ _ _ hi z
  have hbA : b≤A := weight_le_mass _ _ _ hj z
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul haA hbA hb.le (ha.le.trans haA)) ha.le) (Real.exp_pos (-A)).le
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haA (mul_nonneg (ha.le.trans haA) (ha.le.trans haA))) (Real.exp_pos (-A)).le
  have inv : exp (k*(r i)^2) * exp (-k*‖z-p i‖^2) = a⁻¹ := by
    dsimp [a,weight]
    rw [←Real.exp_add,←Real.exp_neg]; congr 1; ring
  rw [mul_assoc 27,inv,←div_eq_mul_inv,le_div_iff₀ ha]
  change a*b*exp (-A)*a ≤ 27
  calc
    _ = (a*b*a)*exp (-A) := by ring
    _ ≤ ((A*A)*A)*exp (-A) := h.trans h'
    _ = A^3*exp (-A) := by ring
    _ ≤ 27 := exp_three_bound (ha.le.trans haA)

theorem single_weight_bound (k : ℝ) (r : ι → ℝ) (p : ι → E) (S : Finset ι) {i : ι}
    (hi : i∈S) (z : E) :
    summand k r p S i z ≤ 4 * exp (k*(r i)^2) * exp (-k*‖z-p i‖^2) := by
  let A := mass k r p S z
  let a := weight k (r i) (p i) z
  have ha : 0<a := weight_pos ..
  have haA : a≤A := weight_le_mass _ _ _ hi z
  have inv : exp (k*(r i)^2) * exp (-k*‖z-p i‖^2) = a⁻¹ := by
    dsimp [a,weight]; rw [←Real.exp_add,←Real.exp_neg]; congr 1; ring
  rw [mul_assoc 4,inv,←div_eq_mul_inv,le_div_iff₀ ha]
  calc
    _ = (a*a)*exp (-A) := by dsimp [summand,a,A]; ring
    _ ≤ (A*A)*exp (-A) := mul_le_mul_of_nonneg_right (mul_le_mul haA haA ha.le (ha.le.trans haA)) (Real.exp_pos _).le
    _ ≤ 4 := by simpa only [sq] using exp_two_bound (ha.le.trans haA)

theorem radial_integrable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℝ} (hk : 0<k) (m : ℕ) :
    Integrable (fun w : E => ‖w‖^m * exp (-k*‖w‖^2)) μ := by
  apply (integrable_fun_norm_addHaar μ (f:=fun y => y^m*exp (-k*y^2))).mpr
  let a := Module.finrank ℝ E-1
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hk (s:=((a+m:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) (a+m)])
  simpa only [Real.rpow_natCast,pow_add,smul_eq_mul,mul_assoc,a] using h

theorem shifted_bound {k : ℝ} (hk : 0<k) (r : ι → ℝ) (p v : ι → E) (S : Finset ι)
    {i : ι} (hi : i∈S) (w : E) {R V : ℝ} (hp : ∀ j ∈ S, ‖p j‖≤R) (hv : ∀ j ∈ S, ‖v j‖≤V) :
    ‖summandDeriv k r p v S i (w+p i)‖ ≤
    (S.card*(2*k*27*exp (k*(r i)^2))*(V+V)) * ((‖w‖+ (R+R))*exp (-k*‖w‖^2)) := by
  let z := w+p i
  let C := 2*k*27*exp (k*(r i)^2)
  have hR := (norm_nonneg _).trans (hp i hi)
  have hV := (norm_nonneg _).trans (hv i hi)
  have hsep (j) (hj : j∈S) : ‖z-p j‖ ≤ ‖w‖+(R+R) := by
    calc
      _ ≤ ‖w+p i‖+‖p j‖ := norm_sub_le .. 
      _ ≤ _ := by linarith [norm_add_le w (p i),hp i hi,hp j hj]
  have hinner (j) (hj : j∈S) : |⟪z-p j,v i-v j⟫_ℝ| ≤ (‖w‖+(R+R))*(V+V) := by
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul (hsep j hj)
      ((norm_sub_le ..).trans (add_le_add (hv i hi) (hv j hj))) (norm_nonneg _)
      (by positivity))
  have hpair (j) (hj : j∈S) := pair_weight_bound k r p S hi hj (w+p i)
  unfold summandDeriv
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j ∈ S, C*exp (-k*‖w‖^2)*((‖w‖+(R+R))*(V+V)) := by
      apply sum_le_sum
      intro j hj
      have B := hpair j hj
      simp only [add_sub_cancel_right] at B
      simp only [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hk,abs_of_pos (weight_pos ..),
        abs_of_pos (Real.exp_pos _),abs_of_pos (by norm_num : (0:ℝ)<2)]
      have H := mul_le_mul_of_nonneg_left B (by positivity : 0 ≤ 2*k)
      have Q := mul_le_mul H (hinner j hj) (abs_nonneg _) (by positivity)
      dsimp [C,z] at *
      simpa only [neg_mul,abs_neg] using (by convert Q using 1 <;> ring)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,C]; ring

end RadialMixture
end

section
namespace RadialMixture
open Finset Real MeasureTheory Filter Set
open scoped InnerProductSpace Topology
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem summand_cont (k : ℝ) (r : ι → ℝ) (p : ι → E) (S : Finset ι) (i : ι) :
    Continuous (summand k r p S i) := by unfold summand mass weight; fun_prop

theorem summandDeriv_cont (k : ℝ) (r : ι → ℝ) (p v : ι → E) (S : Finset ι) (i : ι) :
    Continuous (summandDeriv k r p v S i) := by unfold summandDeriv mass weight; fun_prop

theorem shifted_integrable {k : ℝ} (hk : 0<k) (r : ι → ℝ) (p : ι → E) (S : Finset ι)
    {i : ι} (hi : i∈S) :
    Integrable (fun w => summand k r p S i (w+p i)) μ := by
  have h0 : Integrable (fun w : E => exp (-k*‖w‖^2)) μ := by simpa using radial_integrable μ hk 0
  apply (h0.const_mul (4*exp (k*(r i)^2))).mono'
    (((summand_cont k r p S i).comp (continuous_id.add continuous_const)).aestronglyMeasurable)
  filter_upwards with w
  change ‖summand k r p S i (w+p i)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ summand k r p S i (w+p i) from
    mul_nonneg (weight_pos ..).le (exp_pos _).le)]
  simpa only [add_sub_cancel_right] using single_weight_bound k r p S hi (w+p i)

theorem motion_integral_deriv {k : ℝ} (hk : 0<k) (r : ι → ℝ) (p v : ℝ → ι → E)
    (S : Finset ι) {i : ι} (hi : i∈S) (t : ℝ) {U : Set ℝ} (hU : U∈𝓝 t)
    (R V : ℝ) (hR : ∀ s∈U, ∀ j∈S, ‖p s j‖≤R) (hV : ∀ s∈U, ∀ j∈S, ‖v s j‖≤V)
    (hp : ∀ s∈U, ∀ j, HasDerivAt (fun a => p a j) (v s j) s) :
    Integrable (summandDeriv k r (p t) (v t) S i) μ ∧
    HasDerivAt (fun s => ∫ z, summand k r (p s) S i z ∂μ)
      (∫ z, summandDeriv k r (p t) (v t) S i z ∂μ) t := by
  let F := fun s w => summand k r (p s) S i (w+p s i)
  let G := fun s w => summandDeriv k r (p s) (v s) S i (w+p s i)
  let C := S.card*(2*k*27*exp (k*(r i)^2))*(V+V)
  let B := fun w : E => C*((‖w‖+(R+R))*exp (-k*‖w‖^2))
  have hb : Integrable B μ := by
    have h0 : Integrable (fun w : E => exp (-k*‖w‖^2)) μ := by simpa using radial_integrable μ hk 0
    have h1 : Integrable (fun w : E => ‖w‖*exp (-k*‖w‖^2)) μ := by simpa using radial_integrable μ hk 1
    simpa only [B,add_mul,Pi.add_apply] using (h1.add (h0.const_mul (R+R))).const_mul C
  have hm (s : ℝ) : AEStronglyMeasurable (F s) μ :=
    ((summand_cont k r (p s) S i).comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hg : AEStronglyMeasurable (G t) μ :=
    ((summandDeriv_cont k r (p t) (v t) S i).comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (bound:=B) hU
    (Eventually.of_forall hm) (shifted_integrable μ hk r (p t) S hi) hg
    (ae_of_all μ fun w s hs => shifted_bound hk r (p s) (v s) S hi w (hR s hs) (hV s hs)) hb
    (ae_of_all μ fun w s hs => shifted_deriv k s r p (v s) S i w (hp s hs))
  constructor
  · have h := (measurePreserving_add_right μ (-p t i)).integrable_comp_of_integrable hd.1
    simpa only [Function.comp_def,G,neg_add_cancel_right,add_neg_cancel_right,add_assoc,neg_add_cancel,add_zero] using! h
  · simpa only [F,G,integral_add_right_eq_self] using hd.2

end RadialMixture
end

section
namespace RadialMixture
open Finset Real
open scoped InnerProductSpace
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pair_polynomial (H c : Finset ι → ℝ) (hc : ∀ A, H A = ∑ T ∈ A.powerset, c T)
    (hH : Supermodular H) (p : ι → ℝ) (hp : ∀ k, 0≤p k ∧ p k≤1)
    {S : Finset ι} {i j : ι} (hi : i∈S) (hj : j∈S) (hne : i≠j) :
    0 ≤ ∑ T ∈ S.powerset, if i∈T ∧ j∈T then c T * ∏ k∈T, p k else 0 := by
  let A := (S.erase i).erase j
  have oi : i∉A := fun h => notMem_erase i S (mem_of_mem_erase h)
  have oj : j∉A := Finset.notMem_erase j (S.erase i) 
  have ji : j∈S.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have dec : insert i (insert j A) = S := by simp [A,insert_erase ji,insert_erase hi]
  have formula :
      (∑ T ∈ S.powerset, if i∈T ∧ j∈T then c T * ∏ k∈T, p k else 0) =
      p i * p j * cube (fun T => c (insert i (insert j T))) A p := by
    rw [← dec,sum_powerset_insert (show i∉insert j A by simp [hne,oi])]
    simp only [sum_powerset_insert oj,cube,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro T ht
    have ni : i∉T := fun h => oi (mem_powerset.mp ht h)
    have nj : j∉T := fun h => oj (mem_powerset.mp ht h)
    simp [ni,nj,hne,hne.symm,prod_insert,mul_assoc,mul_left_comm,mul_comm]
  rw [formula]
  exact mul_nonneg (mul_nonneg (hp i).1 (hp j).1) (mixed_cube_nonneg H c hc hH p hp hne oi oj)

theorem extend_pair_sum {S T : Finset ι} (hT : T⊆S) (f : ι → ι → ℝ) :
    ∑ i∈T, ∑ j∈T, f i j = ∑ i∈S, ∑ j∈S, if i∈T ∧ j∈T then f i j else 0 := by
  classical
  symm
  calc
    _ = ∑ i∈S, if i∈T then ∑ j∈T, f i j else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases hit : i∈T
      · simp only [hit,true_and,ite_true,← Finset.sum_filter]
        rw [filter_mem_eq_inter,inter_eq_right.mpr hT]
      · simp [hit]
    _ = _ := by rw [←Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT]

theorem symmetrize (S : Finset ι) (p v : ι → E) (z : E) (h : ι→ι→ℝ) (hs : ∀ i j, h i j=h j i) :
    2*(∑ i∈S, ∑ j∈S, h i j*⟪z-p j,v i-v j⟫_ℝ) =
       ∑ i∈S, ∑ j∈S, h i j*⟪p i-p j,v i-v j⟫_ℝ := by
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  simp only [←sum_add_distrib]
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro j hj
  rw [hs j i,←mul_add,pair_inner]

theorem kernel_sign (S : Finset ι) {k : ℝ} (hk : 0<k) (r : ι→ℝ) (p v : ι→E) (z : E)
    (H : Finset ι → ℝ) (hH : Supermodular H)
    (contraction : ∀ i∈S, ∀ j∈S, ⟪p i-p j,v i-v j⟫_ℝ≤0) :
    0 ≤ ∑ T∈S.powerset, coefficient H T * ∑ i∈T, summandDeriv k r p v T i z := by
  let c := coefficient H
  let a := fun i => weight k (r i) (p i) z
  let w := fun i => exp (-a i)
  let L (i j : ι) := -k*a i*a j*⟪p i-p j,v i-v j⟫_ℝ
  have hp (i) : 0 ≤ w i ∧ w i ≤ 1 := ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (weight_pos ..).le)⟩
  have fs (T : Finset ι) : exp (-mass k r p T z) = ∏ i∈T, w i := by
    rw [←Real.exp_sum,Finset.sum_neg_distrib]; rfl
  have innerForm T : ∑ i∈T, summandDeriv k r p v T i z =
      ∑ i∈T, ∑ j∈T, L i j * ∏ h∈T, w h := by
    let h := fun i j => -k*a i*a j*exp (-mass k r p T z)
    have hs : ∀ i j, h i j=h j i := fun i j => by dsimp [h]; ring
    have ht := symmetrize T p v z h hs
    calc
      _ = 2*(∑ i∈T, ∑ j∈T, h i j*⟪z-p j,v i-v j⟫_ℝ) := by
        simp only [summandDeriv,mul_sum]; apply sum_congr rfl; intro i hi
        apply sum_congr rfl; intro j hj; dsimp [h,a]; ring
      _ = _ := ht.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [L,h]; rw [fs]; ring)
  simp_rw [innerForm]
  have reindex : (∑ T∈S.powerset, c T * ∑ i∈T, ∑ j∈T, L i j * ∏ h∈T, w h) =
      ∑ i∈S, ∑ j∈S, L i j*(∑ T∈S.powerset, if i∈T ∧ j∈T then c T*∏ h∈T,w h else 0) := by
    calc
      _ = ∑ T∈S.powerset, ∑ i∈S, ∑ j∈S, L i j*(if i∈T ∧ j∈T then c T*∏ h∈T,w h else 0) := by
        apply sum_congr rfl; intro T ht
        rw [extend_pair_sum (mem_powerset.mp ht)]
        simp only [mul_sum]
        apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
        split_ifs <;> ring
      _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro i hi; rw [sum_comm]; simp only [mul_sum]
  rw [reindex]
  apply sum_nonneg; intro i hi; apply sum_nonneg; intro j hj
  by_cases eq : i=j
  · subst j; simp [L]
  · have pos := pair_polynomial H c (expand_coefficients H) hH w hp hi hj eq
    exact mul_nonneg (by dsimp [L]; have A := weight_pos k (r i) (p i) z; have B := weight_pos k (r j) (p j) z; dsimp [a]; nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hk.le A.le) B.le) (contraction i hi j hj)]) pos

end RadialMixture
end

section
namespace RadialMixture
open Finset Real MeasureTheory Filter Set
open scoped InnerProductSpace Topology
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def liftedFunctional (k : ℝ) (r : ι → ℝ) (p : ι → E) (S : Finset ι) (H : Finset ι → ℝ) :=
  ∑ T∈S.powerset, coefficient H T * ∑ i∈T, ∫ z, summand k r p T i z ∂μ

theorem lifted_mono (S : Finset ι) {k : ℝ} (hk : 0<k) (r : ι→ℝ) (p v : ℝ→ι→E)
    (H : Finset ι→ℝ) (hH : Supermodular H) (a b : ℝ)
    (hd : ∀ s i, HasDerivAt (fun u => p u i) (v s i) s) (hv : ∀ i, Continuous (fun u => v u i))
    (contract : ∀ i∈S, ∀ j∈S, AntitoneOn (fun t => dist (p t i) (p t j)) (Set.Icc a b)) :
    MonotoneOn (fun s => liftedFunctional μ k r (p s) S H) (Set.Icc a b) := by
  let K := fun t z => ∑ T∈S.powerset, coefficient H T * ∑ i∈T, summandDeriv k r (p t) (v t) T i z
  have hderiv (t : ℝ) : HasDerivAt (fun s => liftedFunctional μ k r (p s) S H) (∫ z, K t z ∂μ) t := by
    let R := (∑ j∈S, ‖p t j‖)+1
    let V := (∑ j∈S, ‖v t j‖)+1
    let U := {s : ℝ | ∀ j∈S, ‖p s j‖<R ∧ ‖v s j‖<V}
    have hu : U∈𝓝 t := by
      apply (eventually_all_finset S).mpr
      intro j hj
      have A := Finset.single_le_sum (fun l (_ : l ∈ S) => norm_nonneg (p t l)) hj
      have B := Finset.single_le_sum (fun l (_ : l ∈ S) => norm_nonneg (v t l)) hj
      exact ((hd t j).continuousAt.norm.eventually_lt_const (by dsimp [R]; linarith)).and
        ((hv j).continuousAt.norm.eventually_lt_const (by dsimp [V]; linarith))
    have hh {T} (hT : T∈S.powerset) {i} (hi : i∈T) := motion_integral_deriv μ hk r p v T hi t hu R V
      (fun s hs j hj => (hs j (mem_powerset.mp hT hj)).1.le)
      (fun s hs j hj => (hs j (mem_powerset.mp hT hj)).2.le) (fun s _ => hd s)
    have int (T) (hT : T∈S.powerset) := integrable_finsetSum T (fun i hi => (hh hT hi).1)
    have eq : (∫ z, K t z ∂μ) =
        ∑ T∈S.powerset, coefficient H T * ∑ i∈T, ∫ z, summandDeriv k r (p t) (v t) T i z ∂μ := by
      unfold K
      rw [integral_finsetSum _ (fun T hT => (int T hT).const_mul _)]
      apply sum_congr rfl; intro T hT
      rw [integral_const_mul,integral_finsetSum _ (fun i hi => (hh hT hi).1)]
    rw [eq]
    exact HasDerivAt.fun_sum (fun T hT => (HasDerivAt.fun_sum (fun i hi => (hh hT hi).2)).const_mul _)
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hderiv t).deriv]
  apply integral_nonneg
  intro z
  apply kernel_sign S hk r _ _ z H hH
  intro i hi j hj
  have hm : AntitoneOn (fun s => dist (p s i) (p s j)^2) (Set.Icc a b) := fun s hs u hu hsu =>
    pow_le_pow_left₀ dist_nonneg (contract i hi j hj hs hu hsu) _
  have e := hm.derivWithin_nonpos (x:=t)
  rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)] at e
  have hh := ((hd t i).sub (hd t j)).norm_sq
  simp only [dist_eq_norm] at e
  simp only [Pi.sub_apply] at hh
  rw [hh.deriv] at e
  linarith

end RadialMixture
end

section
namespace RadialMixture
open Finset Real MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

def extraArea := (volume : Measure ℂ).real (Metric.ball 0 1)
theorem extraArea_pos : 0<extraArea := ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' (measure_ball_lt_top.ne)

theorem radial_slice {A k : ℝ} (ha : 0<A) (hk : 0<k) :
    (∫ w : ℂ, A*exp (k*‖w‖^2)*exp (-(A*exp (k*‖w‖^2)))) = extraArea/k*exp (-A) := by
  let g (u : ℝ) := -exp (-(A*exp (k*u^2)))
  let f (u : ℝ) := A*exp (k*u^2)*exp (-(A*exp (k*u^2)))
  have hd (u : ℝ) : HasDerivAt g (2*k*(u*f u)) u := by
    dsimp [g,f]
    have h := (((((hasDerivAt_id' u).pow 2).const_mul k).exp.const_mul A).neg.exp).neg
    convert h using 1 <;> simp <;> ring
  have l1 : Tendsto (fun x : ℝ => k*x^2) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hk (tendsto_pow_atTop two_ne_zero)
  have l2 : Tendsto (fun x : ℝ => A*exp (k*x^2)) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop ha (Real.tendsto_exp_atTop.comp l1)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g,neg_zero,Function.comp_def] using! (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp l2)).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun u _ => hd u)
    (fun u hu => by dsimp [f]; have := hu.out; positivity) hg
  simp only [integral_const_mul,g,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,
    exp_zero,mul_one,sub_neg_eq_add,zero_add] at h
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) f]
  simp only [Complex.finrank_real_complex, Nat.reduceSub,pow_one,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  change 2*(extraArea*(∫ u in Ioi (0:ℝ), u*f u)) = _
  field_simp
  nlinarith only [congrArg (extraArea*·) h]

abbrev Ambient (E : Type*) [NormedAddCommGroup E] := WithLp 2 (E × ℂ)
def embed (x : E) : Ambient E := WithLp.toLp 2 (x,0)
def liftMeasure (μ : Measure E) : Measure (Ambient E) :=
  (μ.prod volume).map (WithLp.prodContinuousLinearEquiv 2 ℝ E ℂ).symm

instance liftMeasure_haar (μ : Measure E) [μ.IsAddHaarMeasure] : (liftMeasure μ).IsAddHaarMeasure :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℂ).symm.isAddHaarMeasure_map _

theorem weight_slice (k r : ℝ) (p z : E) (w : ℂ) :
    weight k r (embed p) (WithLp.toLp 2 (z,w)) = weight k r p z * exp (k*‖w‖^2) := by
  rw [weight,WithLp.prod_norm_sq_eq_of_L2]
  change exp (k*(‖z-p‖^2+‖w-0‖^2-r^2))=_
  simp only [sub_zero,weight,←Real.exp_add]; congr 1; ring

theorem integral_summands_eq (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℝ} (hk : 0<k)
    (r : ι→ℝ) (p : ι→E) (T : Finset ι) :
    ∑ i∈T, ∫ z, summand k r p T i z ∂μ = ∫ z, mass k r p T z * exp (-mass k r p T z) ∂μ := by
  have hi (i) (hi : i∈T) : Integrable (summand k r p T i) μ := by
    have h := (measurePreserving_add_right μ (-p i)).integrable_comp_of_integrable (shifted_integrable μ hk r p T hi)
    simpa only [Function.comp_def,add_assoc,neg_add_cancel,add_zero] using! h
  rw [←integral_finsetSum T hi]
  apply integral_congr_ae; filter_upwards with z
  simp only [summand,←sum_mul,mass]

end RadialMixture
end

section
namespace RadialMixture
open Finset Real MeasureTheory Set
open scoped InnerProductSpace
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def smoothed (k : ℝ) (r : ι→ℝ) (p : ι→E) (T : Finset ι) (z : E) := exp (-mass k r p T z)

theorem integrable_mass_exp {k : ℝ} (hk : 0<k) (r : ι→ℝ) (p : ι→E) (T : Finset ι) :
    Integrable (fun z => mass k r p T z * exp (-mass k r p T z)) μ := by
  have hi (i) (hi : i∈T) : Integrable (summand k r p T i) μ := by
    have h := (measurePreserving_add_right μ (-p i)).integrable_comp_of_integrable (shifted_integrable μ hk r p T hi)
    simpa only [Function.comp_def,add_assoc,neg_add_cancel,add_zero] using! h
  simpa only [summand,←sum_mul,mass] using! (integrable_finsetSum T hi)

theorem endpoint_slice {k : ℝ} (hk : 0<k) (r : ι→ℝ) (p : ι→E) {T : Finset ι} (hne : T.Nonempty) :
    ∑ i∈T, ∫ z, summand k r (embed ∘ p) T i z ∂liftMeasure μ =
      extraArea/k * ∫ z, smoothed k r p T z ∂μ := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℂ).symm
  let f (v : Ambient E) := mass k r (embed ∘ p) T v * exp (-mass k r (embed ∘ p) T v)
  have hi : Integrable f (liftMeasure μ) := integrable_mass_exp _ hk r _ _
  have hf : Integrable (fun u : E × ℂ => f (e u)) (μ.prod volume) :=
    (integrable_map_measure hi.aestronglyMeasurable e.continuous.measurable.aemeasurable).mp hi
  rw [integral_summands_eq _ hk]
  change (∫ z, f z ∂(μ.prod volume).map e) = _
  rw [integral_map e.continuous.measurable.aemeasurable hi.aestronglyMeasurable,integral_prod _ hf,←integral_const_mul]
  apply integral_congr_ae; filter_upwards with z
  have eq (w : ℂ) : mass k r (embed ∘ p) T (e (z,w)) = mass k r p T z * exp (k*‖w‖^2) := by
    simp only [mass,Function.comp_apply,e,WithLp.prodContinuousLinearEquiv_symm_apply,weight_slice,sum_mul]
  have pos : 0 < mass k r p T z := Finset.sum_pos (fun j _ => weight_pos k (r j) (p j) z) hne
  simpa only [f,eq,smoothed] using! (radial_slice pos hk)

def smoothFunctional (k : ℝ) (r : ι→ℝ) (p : ι→E) (S : Finset ι) (H : Finset ι→ℝ) :=
  ∑ T∈S.powerset, coefficient H T * ∫ z, smoothed k r p T z ∂μ

theorem endpoint_functional {k : ℝ} (hk : 0<k) (r : ι→ℝ) (p : ι→E) (S : Finset ι)
    (H : Finset ι→ℝ) (h0 : H ∅=0) :
    liftedFunctional (liftMeasure μ) k r (embed ∘ p) S H = extraArea/k * smoothFunctional μ k r p S H := by
  unfold liftedFunctional smoothFunctional
  rw [mul_sum]
  apply sum_congr rfl; intro T hT
  rcases T.eq_empty_or_nonempty with rfl | hn
  · have c : coefficient H ∅ = 0 := by rw [expand_coefficients H ∅] at h0; simpa using h0
    simp [c]
  · rw [endpoint_slice μ hk r p hn]; ring

end RadialMixture
end

section
namespace RadialMixture
open Finset Real MeasureTheory Filter Set Metric
open scoped InnerProductSpace Topology
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def cap (r : ι→ℝ) (p : ι→E) (T : Finset ι) := {z : E | ∀ j∈T, dist z (p j) ≤ r j}
def covered (r : ι→ℝ) (p : ι→E) (S : Finset ι) (z : E) := S.filter fun i => dist z (p i) ≤ r i
def ballFunctional (r : ι→ℝ) (p : ι→E) (S : Finset ι) (H : Finset ι→ℝ) :=
  ∫ z, H (covered r p S z) ∂μ

theorem cap_closed (r : ι→ℝ) (p : ι→E) (T : Finset ι) : IsClosed (cap r p T) := by
  have eq : cap r p T = ⋂ i∈T, closedBall (p i) (r i) := by ext z; simp [cap]
  rw [eq]; exact isClosed_biInter fun i _ => isClosed_closedBall

theorem smoothed_limit (r : ι→ℝ) (hr : ∀ i, 0≤r i) (p : ι→E) {T : Finset ι} (hn : T.Nonempty) :
    Tendsto (fun n : ℕ => ∫ z, smoothed (n+1) r p T z ∂μ) atTop (𝓝 (μ.real (cap r p T))) := by
  obtain ⟨i,hi⟩ := hn
  let B := fun z : E => exp ((r i)^2) * exp (-1*‖z-p i‖^2)
  have h0 : Integrable (fun z : E => exp (-1*‖z‖^2)) μ := by simpa using radial_integrable μ (by norm_num : (0:ℝ)<1) 0
  have hB : Integrable B μ := by
    have h := (measurePreserving_add_right μ (-p i)).integrable_comp_of_integrable h0
    simpa only [B,sub_eq_add_neg,Function.comp_def] using! h.const_mul (exp ((r i)^2))
  rw [←integral_indicator_one (cap_closed r p T).measurableSet]
  apply tendsto_integral_of_dominated_convergence B (fun n => by unfold smoothed mass weight; fun_prop) hB
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (show 0<smoothed ((n:ℝ)+1) r p T z from exp_pos _)]
    let s := ‖z-p i‖^2-(r i)^2
    let A := mass (n+1) r p T z
    have hA : exp ((n+1)*s) ≤ A := weight_le_mass _ _ _ hi z
    have rep : B z = exp (-s) := by dsimp [B,s]; rw [←Real.exp_add]; congr 1; ring
    rw [rep]; change exp (-A) ≤ exp (-s)
    apply Real.exp_le_exp.mpr
    have pos : 0 < exp ((n+1)*s) := exp_pos _
    by_cases hs : 0≤s
    · have h := Real.add_one_le_exp (((n:ℝ)+1)*s)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hs]
    · linarith
  · have ae (i : ι) : ∀ᵐ z ∂μ, dist z (p i) ≠ r i := by
      rw [ae_iff]; simpa only [not_ne_iff,Metric.sphere] using! Measure.addHaar_sphere μ (p i) (r i)
    filter_upwards [(eventually_all_finset T).mpr fun j _ => ae j] with z hz
    have seq : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    by_cases H : z∈cap r p T
    · rw [Set.indicator_of_mem H,Pi.one_apply]
      have small (j) (hj : j∈T) : Tendsto (fun n : ℕ => weight (n+1) (r j) (p j) z) atTop (𝓝 0) := by
        have lt := (H j hj).lt_of_ne (hz j hj)
        rw [dist_eq_norm] at lt
        exact Real.tendsto_exp_atBot.comp (seq.atTop_mul_const_of_neg (show ‖z-p j‖^2-(r j)^2<0 by nlinarith [norm_nonneg (z-p j)]))
      have h := (tendsto_finsetSum T small).neg
      simpa only [smoothed,mass,sum_const_zero,neg_zero,Real.exp_zero] using! Real.continuous_exp.continuousAt.tendsto.comp h
    · rw [Set.indicator_of_notMem H]
      change ¬∀ i∈T, dist z (p i) ≤ r i at H
      push Not at H
      obtain ⟨j,hj,lt⟩ := H
      rw [dist_eq_norm] at lt
      have big : Tendsto (fun n : ℕ => weight (n+1) (r j) (p j) z) atTop atTop :=
        Real.tendsto_exp_atTop.comp (seq.atTop_mul_const (show 0<‖z-p j‖^2-(r j)^2 by nlinarith [hr j]))
      have A := tendsto_atTop_mono (fun n : ℕ => weight_le_mass ((n:ℝ)+1) r p hj z) big
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp A)

theorem integral_expansion (r : ι→ℝ) (p : ι→E) (S : Finset ι) (H : Finset ι→ℝ) (hz : H ∅=0) :
    ballFunctional μ r p S H = ∑ T∈S.powerset, coefficient H T * μ.real (cap r p T) := by
  classical
  have c0 : coefficient H ∅=0 := by rw [expand_coefficients H ∅] at hz; simpa using hz
  let f (T : Finset ι) := (cap r p T).indicator (fun _ => coefficient H T)
  have hf (T : Finset ι) : Integrable (f T) μ := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp [f,c0]
    · apply (integrable_indicator_iff (cap_closed r p T).measurableSet).mpr
      exact integrableOn_const (measure_ne_top_of_subset (fun z hz => (hz i hi : dist z (p i) ≤ r i)) measure_closedBall_lt_top.ne)
  have eq (z : E) : H (covered r p S z) = ∑ T∈S.powerset, f T z := by
    rw [expand_coefficients H (covered r p S z)]
    symm
    calc
      _ = ∑ T∈S.powerset.filter (fun T => T⊆covered r p S z), coefficient H T := by
        rw [Finset.sum_filter]; apply sum_congr rfl; intro T ht
        have iff : z∈cap r p T ↔ T⊆covered r p S z := by
          exact ⟨fun h i hi => mem_filter.mpr ⟨mem_powerset.mp ht hi,h i hi⟩,fun h i hi => (mem_filter.mp (h hi)).2⟩
        simp [f,Set.indicator,iff]
      _ = _ := by
        congr 1; ext T
        simp only [mem_filter,Finset.mem_powerset,and_iff_right_iff_imp]
        exact fun h => h.trans (filter_subset ..)
  unfold ballFunctional
  simp_rw [eq]
  rw [integral_finsetSum _ (fun T _ => hf T)]
  apply sum_congr rfl; intro T hT
  dsimp only [f]; rw [integral_indicator (cap_closed r p T).measurableSet,setIntegral_const,smul_eq_mul,mul_comm]

theorem balls_limit (r : ι→ℝ) (hr : ∀ i, 0≤r i) (p : ι→E) (S : Finset ι)
    (H : Finset ι→ℝ) (h0 : H ∅=0) :
    Tendsto (fun n : ℕ => smoothFunctional μ (n+1) r p S H) atTop (𝓝 (ballFunctional μ r p S H)) := by
  rw [integral_expansion μ r p S H h0]
  apply tendsto_finsetSum
  intro T hT
  rcases T.eq_empty_or_nonempty with rfl | hn
  · have c : coefficient H ∅=0 := by rw [expand_coefficients H ∅] at h0; simpa using h0
    simp [c]
  · exact (smoothed_limit μ r hr p hn).const_mul _

end RadialMixture
end

section
namespace RadialMixture
open Filter Set Finset Real MeasureTheory
open scoped Topology
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem functional_limit (S : Finset ι) {k : ℝ} (hk : 0<k) (r : ι→ℝ) (H : Finset ι→ℝ)
    (p : ℕ→ι→E) (P : ι→E) (h : ∀ j, Tendsto (fun n => p n j) atTop (𝓝 (P j))) :
    Tendsto (fun n => liftedFunctional μ k r (p n) S H) atTop (𝓝 (liftedFunctional μ k r P S H)) := by
  apply tendsto_finsetSum; intro T hT; apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum; intro i hi
  let F (a : ι→E) (w : E) := summand k r a T i (w+a i)
  have bound (a : ι→E) (w : E) : ‖F a w‖ ≤ 4*exp (k*(r i)^2)*exp (-k*‖w‖^2) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤F a w from mul_nonneg (weight_pos ..).le (exp_pos _).le)]
    simpa only [F,add_sub_cancel_right] using single_weight_bound k r a T hi (w+a i)
  have point (w : E) : Tendsto (fun n => F (p n) w) atTop (𝓝 (F P w)) := by
    have powLim (j) : Tendsto (fun n => weight k (r j) (p n j) (w+p n i)) atTop (𝓝 (weight k (r j) (P j) (w+P i))) := by
      have hh := ((((h i).const_add w).sub (h j)).norm.pow 2).sub_const ((r j)^2)
      exact Real.continuous_exp.continuousAt.tendsto.comp (hh.const_mul k)
    exact (powLim i).mul (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_finsetSum T fun j _ => powLim j).neg)
  have gauss : Integrable (fun w : E => exp (-k*‖w‖^2)) μ := by simpa using radial_integrable μ hk 0
  have lim := tendsto_integral_of_dominated_convergence (μ:=μ)
    (fun w : E => 4*exp (k*(r i)^2)*exp (-k*‖w‖^2))
    (fun n => ((summand_cont k r (p n) T i).comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (gauss.const_mul _) (fun n => ae_of_all μ (bound (p n))) (ae_of_all μ point)
  simpa only [F,Function.comp_def,Pi.add_apply,id_eq,integral_add_right_eq_self] using! lim

end RadialMixture
end

section
namespace RadialMixture
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lifted (x y : E) (t : ℝ) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (((1+Real.cos t)/2) • x + ((1-Real.cos t)/2) • y,
    (Real.sin t/2) • (x-y))

theorem lifted_zero_pi (x y : E) :
    lifted x y 0 = WithLp.toLp 2 (x,0) ∧ lifted x y Real.pi = WithLp.toLp 2 (y,0) := by
  simp [lifted]

theorem lifted_sub (a b x y : E) (t : ℝ) :
    lifted a b t - lifted x y t = lifted (a-x) (b-y) t := by
  apply (WithLp.equiv 2 (E × E)).injective
  change (_,_) = (_,_)
  apply Prod.ext
  · change (((1+Real.cos t)/2) • a + ((1-Real.cos t)/2) • b) - (((1+Real.cos t)/2) • x + ((1-Real.cos t)/2) • y) = ((1+Real.cos t)/2) • (a-x) + ((1-Real.cos t)/2) • (b-y)
    simp only [smul_sub]; abel
  · change (Real.sin t/2) • (a-b) - (Real.sin t/2) • (x-y) = (Real.sin t/2) • ((a-x)-(b-y))
    simp only [smul_sub]; abel

theorem lifted_distance (a b x y : E) (t : ℝ) :
    dist (lifted a b t) (lifted x y t)^2 =
    (1+Real.cos t)/2 * dist a x^2 + (1-Real.cos t)/2 * dist b y^2 := by
  rw [dist_eq_norm,lifted_sub,WithLp.prod_norm_sq_eq_of_L2]
  simp only [dist_eq_norm]
  change ‖((1+Real.cos t)/2) • (a-x) + ((1-Real.cos t)/2) • (b-y)‖^2 + ‖(Real.sin t/2) • ((a-x)-(b-y))‖^2 = _
  rw [norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [norm_sub_sq_real (a-x) (b-y)]
  simp only [real_inner_smul_left,real_inner_smul_right]
  have h := Real.sin_sq_add_cos_sq t
  linear_combination (‖a-x‖^2+‖b-y‖^2-2*⟪a-x,b-y⟫_ℝ)/4*h

theorem lifted_antitone (a b x y : E) (hc : dist b y ≤ dist a x) :
    AntitoneOn (fun t => dist (lifted a b t) (lifted x y t)) (Set.Icc 0 Real.pi) := by
  intro s hs t ht hst
  have h := Real.antitoneOn_cos hs ht hst
  have q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (sq_le_sq' (by linarith [show 0 ≤ dist b y from dist_nonneg]) hc))
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [lifted_distance,lifted_distance]
  linarith

end RadialMixture
end

section
namespace RadialMixture
open Set MeasureTheory Filter Metric Finset
open scoped Topology
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def hinge (b a : ℝ) := max (a-b) 0
def ballWeight (p : E) (r a : ℝ) (z : E) := (closedBall p r).indicator (fun _ => a) z
def BallHingeDominates (S : Finset ι) (x y : ι→E) : Prop :=
  ∀ (m : ℕ) (label : Fin m→ι), (∀ j,label j∈S) → ∀ (a r : Fin m→ℝ), (∀ j,0≤a j) →
    (∀ j,0≤r j) → ∀ b : ℝ,0≤b →
    (∫ z : E,hinge b (∑ j,ballWeight (x (label j)) (r j) (a j) z)) ≤
      ∫ z : E,hinge b (∑ j,ballWeight (y (label j)) (r j) (a j) z)
def profileSum (S : Finset ι) (p : ι→E) (g : ι→ℝ→ℝ) (z : E) := ∑ i∈S,g i ‖z-p i‖
def Majorizes (low high : E→ℝ) : Prop :=
  (∫ z,low z)=(∫ z,high z) ∧ ∀ b : ℝ, 0≤b → (∫ z,hinge b (low z))≤∫ z,hinge b (high z)
def IsRadialProfile (g : ℝ→ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Prop :=
  (∀ r, 0≤r → 0≤g r) ∧ AntitoneOn g (Ioi 0) ∧ Integrable (fun z : E => g ‖z‖)
theorem BallHingeDominates.finite {S : Finset ι} {x y : ι→E} (h : BallHingeDominates S x y)
    {J : Type*} [Fintype J] (l : J→ι) (hl : ∀ j,l j∈S) (a r : J→ℝ) (ha : ∀ j,0≤a j)
    (hr : ∀ j,0≤r j) {b : ℝ} (hb : 0≤b) :
    (∫ z : E,hinge b (∑ j,ballWeight (x (l j)) (r j) (a j) z)) ≤
      ∫ z : E,hinge b (∑ j,ballWeight (y (l j)) (r j) (a j) z) := by
  classical
  let e := (Fintype.equivFin J).symm
  have comp (p : ι→E) (z : E) : (∑ j,ballWeight (p (l (e j))) (r (e j)) (a (e j)) z) = ∑ j,ballWeight (p (l j)) (r j) (a j) z :=
    e.sum_comp (fun j => ballWeight (p (l j)) (r j) (a j) z)
  simpa only [comp] using h _ (fun j => l (e j)) (fun j => hl _) (fun j => a (e j)) (fun j => r (e j)) (fun j => ha _) (fun j => hr _) b hb

def levels (g : ℝ→ℝ) (N : ℕ) (q : ℝ) := insert 0 {s : ℝ | 0<s ∧ s≤N ∧ q≤g s}
def radiusOf (g : ℝ→ℝ) (N : ℕ) (q : ℝ) := sSup (levels g N q)
theorem levels_bdd (g : ℝ→ℝ) (N : ℕ) (q : ℝ) : BddAbove (levels g N q) := by
  refine ⟨N,fun s h => ?_⟩;rcases h with h|h
  · simpa [h]
  · exact h.2.1
theorem radiusOf_nn (g : ℝ→ℝ) (N : ℕ) (q : ℝ) : 0≤radiusOf g N q :=
  le_csSup (levels_bdd _ _ _) (Set.mem_insert _ _)
theorem radiusOf_iff {g : ℝ→ℝ} (h : AntitoneOn g (Ioi 0)) {N : ℕ} {q s : ℝ}
    (hs : 0<s) (hne : s≠radiusOf g N q) : s≤radiusOf g N q ↔ s≤N ∧ q≤g s := by
  constructor
  · intro le
    obtain ⟨t,ht,st⟩ := exists_lt_of_lt_csSup (show (levels g N q).Nonempty from ⟨0,Set.mem_insert _ _⟩) (lt_of_le_of_ne le hne)
    rcases ht with e|ht
    · exfalso;linarith
    · exact ⟨st.le.trans ht.2.1,ht.2.2.trans (h hs ht.1 st.le)⟩
  · intro h
    exact le_csSup (levels_bdd _ _ _) (Set.mem_insert_of_mem _ ⟨hs,h⟩)

def height (N : ℕ) (j : ℕ) : ℝ := (j+1 : ℕ)/ (N:ℝ)
def stepAt (g : ℝ→ℝ) (N : ℕ) (p z : E) := ∑ j : Fin (N^2),ballWeight p (radiusOf g N (height N j)) (1/(N:ℝ)) z
theorem step_eq {g : ℝ→ℝ} (hg : AntitoneOn g (Ioi 0)) (N : ℕ) (hN : 0<N) (p : E) :
    ∀ᵐ z ∂volume, stepAt g N p z = if ‖z-p‖≤N then ((min (N^2) ⌊(N:ℝ)*g ‖z-p‖⌋₊ : ℕ):ℝ)/N else 0 := by
  classical
  have ae (j : Fin (N^2)) : ∀ᵐ z : E ∂volume, ‖z-p‖≠radiusOf g N (height N j) := by
    have h := Measure.addHaar_sphere (volume : Measure E) p (radiusOf g N (height N j))
    rw [ae_iff];simp only [Classical.not_not];convert h using 2;ext z;simp [mem_sphere,dist_eq_norm]
  filter_upwards [ae_all_iff.mpr ae,volume.ae_ne p] with z hz zp
  have ns : 0<‖z-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr zp)
  have nn : 0<(N:ℝ) := by exact_mod_cast hN
  have eq (j : Fin (N^2)) : ballWeight p (radiusOf g N (height N j)) (1/(N:ℝ)) z =
      if ‖z-p‖≤N ∧ (j:ℕ)<⌊(N:ℝ)*g ‖z-p‖⌋₊ then 1/(N:ℝ) else 0 := by
    unfold ballWeight Set.indicator
    simp only [mem_closedBall,dist_eq_norm,radiusOf_iff hg ns (hz _)]
    have hh : height N j≤g ‖z-p‖ ↔ (j:ℕ)<⌊(N:ℝ)*g ‖z-p‖⌋₊ := by
      rw [Nat.lt_iff_add_one_le,Nat.le_floor_iff' (by omega),height,div_le_iff₀ nn,mul_comm]
    simp only [hh]
  unfold stepAt;simp_rw [eq]
  by_cases le : ‖z-p‖≤N
  · simp only [le,true_and,ite_true]
    rw [←Finset.sum_range (fun j => if j<⌊(N:ℝ)*g ‖z-p‖⌋₊ then 1/(N:ℝ) else 0)]
    rw [←Finset.sum_filter]
    have hr : (Finset.range (N^2)).filter (fun j => j<⌊(N:ℝ)*g ‖z-p‖⌋₊)=Finset.range (min (N^2) ⌊(N:ℝ)*g ‖z-p‖⌋₊) := by ext; simp [lt_min_iff]
    rw [hr];simp [div_eq_mul_inv]
  · simp [le]

theorem step_meas (g : ℝ→ℝ) (N : ℕ) (p : E) : Measurable (stepAt g N p) := by
  unfold stepAt ballWeight
  apply Finset.measurable_fun_sum;intro _ _;exact measurable_const.indicator measurableSet_closedBall
theorem step_nonneg (g : ℝ→ℝ) (N : ℕ) (p z : E) : 0≤stepAt g N p z := by
  apply sum_nonneg;intro j _;exact Set.indicator_nonneg (fun _ _ => by positivity) _
theorem step_bound {g : ℝ→ℝ} (hg : IsRadialProfile g E) (n : ℕ) (p : E) :
    ∀ᵐ z, stepAt g (n+1) p z≤g ‖z-p‖ := by
  filter_upwards [step_eq hg.2.1 (n+1) (by omega) p] with z h
  rw [h];split_ifs
  · rw [div_le_iff₀ (by positivity),mul_comm (g _)]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg (by positivity) (hg.1 _ (norm_nonneg _))))
  · exact hg.1 _ (norm_nonneg _)
theorem step_limit {g : ℝ→ℝ} (hg : IsRadialProfile g E) (p : E) :
    ∀ᵐ z,Tendsto (fun n : ℕ => stepAt g (n+1) p z) atTop (𝓝 (g ‖z-p‖)) := by
  have ae (n : ℕ) := step_eq hg.2.1 (n+1) (by omega) p
  filter_upwards [ae_all_iff.mpr ae,ae_all_iff.mpr (fun n => step_bound hg n p)] with z eq ub
  let u := g ‖z-p‖
  have pos : 0≤u := hg.1 _ (norm_nonneg _)
  have cutoff : ∀ᶠ n : ℕ in atTop, ‖z-p‖≤(n+1:ℕ) ∧ u≤(n+1:ℕ) := by
    filter_upwards [eventually_ge_atTop ⌈max ‖z-p‖ u⌉₊] with n hn
    have b : max ‖z-p‖ u ≤ (n+1:ℕ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈max ‖z-p‖ u⌉₊≤n+1 by omega))
    exact ⟨(le_max_left _ _).trans b,(le_max_right _ _).trans b⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n : ℕ => u-1/(n+1:ℕ))
      (h:=fun _ => u) _ tendsto_const_nhds _ (Eventually.of_forall ub)
  · simpa only [Nat.cast_add,Nat.cast_one,sub_zero] using (tendsto_const_nhds (x:=u)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  · filter_upwards [cutoff] with n hn
    let N := n+1
    have np : 0<(N:ℝ) := by dsimp [N];positivity
    have ub' : ⌊(N:ℝ)*u⌋₊≤N^2 := by
      apply Nat.floor_le_of_le;push_cast;rw [pow_two];exact mul_le_mul_of_nonneg_left hn.2 np.le
    rw [eq n,if_pos hn.1];change u-1/(N:ℝ)≤((min (N^2) ⌊(N:ℝ)*u⌋₊ : ℕ):ℝ)/N
    rw [min_eq_right ub',le_div_iff₀ np]
    have h := Nat.sub_one_lt_floor ((N:ℝ)*u)
    field_simp [np.ne'];rw [mul_comm (N:ℝ) u] at h;linarith

theorem profile_shift_int {g : ℝ→ℝ} (hg : IsRadialProfile g E) (p : E) : Integrable (fun z : E => g ‖z-p‖) := by
  simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_right volume (-p)).integrable_comp_of_integrable hg.2.2
theorem sum_profile_int {S : Finset ι} {g : ι→ℝ→ℝ} (hg : ∀ i∈S,IsRadialProfile (g i) E) (p : ι→E) :
    Integrable (profileSum S p g) := integrable_finsetSum _ (fun i hi => profile_shift_int (hg i hi) _)
theorem profile_hinge_limit {S : Finset ι} {g : ι→ℝ→ℝ} (hg : ∀ i∈S,IsRadialProfile (g i) E) (p : ι→E) {b : ℝ} (hb : 0≤b) :
    Tendsto (fun n : ℕ => ∫ z : E,hinge b (∑ i∈S,stepAt (g i) (n+1) (p i) z)) atTop (𝓝 (∫ z,hinge b (profileSum S p g z))) := by
  classical
  apply tendsto_integral_of_dominated_convergence (profileSum S p g)
  · intro n;unfold hinge;apply Measurable.aestronglyMeasurable
    exact ((Finset.measurable_fun_sum _ (fun i _ => step_meas _ _ _)).sub measurable_const).max measurable_const
  · exact sum_profile_int hg p
  · intro n
    have all := (ae_ball_iff (S:=↑S) (Finset.countable_toSet S)).mpr (fun i hi => step_bound (hg i hi) n (p i))
    filter_upwards [all] with z hz
    have nn : 0≤profileSum S p g z := sum_nonneg (fun i hi => (hg i hi).1 _ (norm_nonneg _))
    unfold hinge;rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ hb).trans (sum_le_sum (fun i hi => hz i hi))) nn
  · have all := (ae_ball_iff (S:=↑S) (Finset.countable_toSet S)).mpr (fun i hi => step_limit (hg i hi) (p i))
    filter_upwards [all] with z hz
    exact ((tendsto_finsetSum _ (fun i hi => hz i hi)).sub tendsto_const_nhds).max tendsto_const_nhds

theorem profiles_of_ball_hinges {S : Finset ι} {x y : ι→E} (h : BallHingeDominates S x y)
    {g : ι→ℝ→ℝ} (hg : ∀ i∈S,IsRadialProfile (g i) E) : Majorizes (profileSum S x g) (profileSum S y g) := by
  classical
  constructor
  · unfold profileSum
    rw [integral_finsetSum _ (fun i hi => profile_shift_int (hg i hi) _),integral_finsetSum _ (fun i hi => profile_shift_int (hg i hi) _)]
    apply sum_congr rfl;intro i hi
    simpa only [sub_eq_add_neg] using (integral_add_right_eq_self (μ:=volume) (fun z : E => g i ‖z‖) (-x i)).trans (integral_add_right_eq_self (μ:=volume) (fun z : E => g i ‖z‖) (-y i)).symm
  · intro b hb
    apply le_of_tendsto_of_tendsto (profile_hinge_limit hg x hb) (profile_hinge_limit hg y hb)
    apply Eventually.of_forall;intro n
    let N := n+1
    let J := {i // i∈S} × Fin (N^2)
    let l (j : J) := j.1.1
    let r (j : J) := radiusOf (g (l j)) N (height N j.2)
    let a (_ : J) := 1/(N:ℝ)
    have e (p : ι→E) (z : E) : (∑ j : J,ballWeight (p (l j)) (r j) (a j) z)=∑ i∈S,stepAt (g i) N (p i) z := by
      rw [Fintype.sum_prod_type]
      exact S.sum_attach (fun i => stepAt (g i) N (p i) z)
    simpa only [e] using h.finite l (fun j => j.1.2) a r (fun j => by dsimp [a];positivity) (fun j => radiusOf_nn _ _ _) hb
end RadialMixture
end

section
namespace RadialMixture
open Finset Set MeasureTheory Filter Real Metric
open scoped Topology InnerProductSpace
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

/-- Continuously differentiable contractions, their concatenations, and endpoint limits. -/
inductive ContractingMotion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Finset ι) :
    (ι → F) → (ι → F) → Prop
  | refl (x) : ContractingMotion S x x
  | piece (p : ℝ → ι → F) (a b : ℝ) (hab : a≤b)
      (smooth : ∀ i, ContDiff ℝ 1 (fun s => p s i))
      (contract : ∀ i∈S, ∀ j∈S, AntitoneOn (fun t => dist (p t i) (p t j)) (Set.Icc a b)) :
      ContractingMotion S (p a) (p b)
  | limit (x y : ι → F) (A B : ℕ → ι → F) (pieces : ∀ n, ContractingMotion S (A n) (B n))
      (start : ∀ i, Filter.Tendsto (fun n => A n i) Filter.atTop (nhds (x i)))
      (finish : ∀ i, Filter.Tendsto (fun n => B n i) Filter.atTop (nhds (y i))) :
      ContractingMotion S x y
  | trans {x y z} : ContractingMotion S x y → ContractingMotion S y z → ContractingMotion S x z

theorem supermodular_balls (μ : Measure E) [μ.IsAddHaarMeasure] (S : Finset ι)
    (p q : ι→E) (motion : ContractingMotion S (embed ∘ p) (embed ∘ q))
    (r : ι→ℝ) (hr : ∀ i, 0≤r i) (H : Finset ι→ℝ) (h0 : H ∅=0) (hH : Supermodular H) :
    ballFunctional μ r p S H ≤ ballFunctional μ r q S H := by
  apply le_of_tendsto_of_tendsto' (balls_limit μ r hr p S H h0) (balls_limit μ r hr q S H h0)
  intro n
  let k : ℝ := n+1
  have hk : 0<k := by dsimp [k]; positivity
  have mono {A B : ι→Ambient E} (h : ContractingMotion S A B) :
      liftedFunctional (liftMeasure μ) k r A S H ≤ liftedFunctional (liftMeasure μ) k r B S H := by
    induction h with
    | refl => exact le_rfl
    | piece P a b hab hs hc =>
      have d (i) := (hs i).differentiable (by norm_num)
      have cv (i) := (hs i).continuous_deriv (by norm_num)
      exact lifted_mono (liftMeasure μ) S hk r P (fun t i => deriv (fun s => P s i) t) H hH a b
        (fun s i => (d i s).hasDerivAt) cv hc ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
    | limit x y A B _ hx hy ih =>
      exact le_of_tendsto_of_tendsto' (functional_limit _ S hk r H A x hx) (functional_limit _ S hk r H B y hy) ih
    | trans _ _ h1 h2 => exact h1.trans h2
  have h := mono motion
  rw [endpoint_functional μ hk r p S H h0,endpoint_functional μ hk r q S H h0] at h
  exact (mul_le_mul_iff_right₀ (div_pos extraArea_pos hk)).mp h

theorem ContractingMotion.relabel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Finset ι} {a b : ι→F} (motion : ContractingMotion S a b) {m : ℕ} (g : Fin m→ι) (hg : ∀ i,g i∈S) :
    ContractingMotion Finset.univ (a ∘ g) (b ∘ g) := by
  induction motion with
  | refl => exact .refl _
  | piece p s t hst sm hc =>
    exact .piece (fun u i => p u (g i)) s t hst (fun i => sm _) (fun i _ j _ => hc _ (hg i) _ (hg j))
  | limit x y A B _ hx hy ih =>
    exact .limit _ _ _ _ ih (fun i => hx (g i)) (fun i => hy (g i))
  | trans _ _ h1 h2 => exact h1.trans h2

theorem ball_hinges_of_motion (S : Finset ι)
    (p q : ι→E) (motion : ContractingMotion S (embed ∘ p) (embed ∘ q)) : BallHingeDominates S p q := by
  intro m g hg a r ha hr b hb
  let H (T : Finset (Fin m)) := max ((∑ j∈T, a j)-b) 0
  have h := supermodular_balls volume univ (p ∘ g) (q ∘ g) (motion.relabel g hg) r hr H
    (by simp [H,neg_nonpos.mpr hb]) (hinge_supermodular a ha b)
  have E1 (x : ι→E) (z : E) : H (covered r (x ∘ g) univ z) = hinge b (∑ j, ballWeight (x (g j)) (r j) (a j) z) := by
    simp only [H,covered,Finset.sum_filter,hinge,ballWeight,Set.indicator,Metric.mem_closedBall,Function.comp_apply]
  simpa only [ballFunctional,E1] using h

theorem planar_motion (S : Finset ι) (p q : ι→ℂ) (h : ∀ i∈S, ∀ j∈S, dist (q i) (q j) ≤ dist (p i) (p j)) :
    ContractingMotion S (embed ∘ p) (embed ∘ q) := by
  let P := fun t i => lifted (p i) (q i) t
  have hP (i) : ContDiff ℝ 1 (fun s => P s i) := by
    change ContDiff ℝ 1 (fun s => (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm
      (((1+Real.cos s)/2) • p i + ((1-Real.cos s)/2) • q i,(Real.sin s/2) • (p i-q i)))
    fun_prop
  have m := ContractingMotion.piece (S:=S) P 0 Real.pi Real.pi_pos.le hP
    (fun i hi j hj => lifted_antitone _ _ _ _ (h i hi j hj))
  have h0 : P 0 = embed ∘ p := funext fun i => (lifted_zero_pi (p i) (q i)).1
  have h1 : P Real.pi = embed ∘ q := funext fun i => (lifted_zero_pi (p i) (q i)).2
  rwa [h0,h1] at m

end RadialMixture
end

section
namespace RadialMixture
open Set MeasureTheory Filter
open scoped Topology ENNReal
def noise (g : ℝ→ℝ) (z : ℂ) := g ‖z‖
def signalDensity (μ : Measure ℂ) (T : ℂ→ℂ) (g : ℝ→ℝ) (z : ℂ) := ∫ u,noise g (z-T u) ∂μ

theorem noise_meas {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) : Measurable (noise g) := by
  apply measurable_of_measurable_on_compl_singleton (0:ℂ)
  let r (z : ({0}ᶜ : Set ℂ)) : Ioi (0:ℝ) := ⟨‖(z:ℂ)‖,norm_pos_iff.mpr z.2⟩
  have hr : Measurable r := (measurable_norm.comp measurable_subtype_coe).subtype_mk
  have a : Antitone (fun s : Ioi (0:ℝ) => g s) := fun a b h => hg.2.1 a.2 b.2 h
  exact a.measurable.comp hr
def shiftMap (p : ℂ) : C(ℂ,ℂ) := ⟨(· - p),continuous_id.sub continuous_const⟩
theorem shiftPres (p : ℂ) : MeasurePreserving (shiftMap p) (volume : Measure ℂ) volume :=
  measurePreserving_add_right volume (-p)
def shiftLp (f : ℂ→ℝ) (hf : Integrable f) (p : ℂ) : Lp ℝ 1 (volume : Measure ℂ) :=
  Lp.compMeasurePreserving (shiftMap p) (shiftPres p) (hf.toL1 f)
theorem shiftLp_cont (f : ℂ→ℝ) (hf : Integrable f) : Continuous (shiftLp f hf) := by
  have hmap : Continuous shiftMap :=
    (ContinuousMap.continuous_of_continuous_uncurry shiftMap (by change Continuous (fun p : ℂ × ℂ => p.2-p.1);fun_prop))
  exact continuous_const.compMeasurePreservingLp hmap shiftPres ENNReal.one_ne_top
theorem shiftLp_ae (f : ℂ→ℝ) (hf : Integrable f) (p : ℂ) :
    (fun z => shiftLp f hf p z)=ᵐ[volume] fun z => f (z-p) := by
  apply (Lp.coeFn_compMeasurePreserving (hf.toL1 f) (shiftPres p)).trans
  exact (shiftPres p).quasiMeasurePreserving.ae_eq hf.coeFn_toL1
theorem shift_dist (f : ℂ→ℝ) (hf : Integrable f) (p q : ℂ) :
    dist (shiftLp f hf p) (shiftLp f hf q) = ∫ z,|f (z-p)-f (z-q)| := by
  rw [L1.dist_eq_integral_dist];apply integral_congr_ae
  filter_upwards [shiftLp_ae f hf p,shiftLp_ae f hf q] with z h j
  rw [h,j,Real.dist_eq]
theorem shift_dist_le (f : ℂ→ℝ) (hf : Integrable f) (p q : ℂ) :
    dist (shiftLp f hf p) (shiftLp f hf q)≤2*‖hf.toL1 f‖ := by
  apply (dist_le_norm_add_norm _ _).trans
  simp only [shiftLp,Lp.norm_compMeasurePreserving];ring_nf;exact le_rfl

theorem shifted_joint {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {T : ℂ→ℂ} (hT : Measurable T) : Integrable (fun p : ℂ × ℂ => noise g (p.2-T p.1)) (μ.prod volume) := by
  have hm : Measurable (fun p : ℂ × ℂ => noise g (p.2-T p.1)) := (noise_meas hg).comp (measurable_snd.sub (hT.comp measurable_fst))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun x => profile_shift_int hg (T x)),?_⟩
  have const (x : ℂ) : (∫ z : ℂ,‖noise g (z-T x)‖) = ∫ z : ℂ,‖noise g z‖ :=
    integral_add_right_eq_self (μ:=volume) (fun z : ℂ => ‖noise g z‖) (-T x)
  simp_rw [const];exact integrable_const _
theorem signal_int {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {T : ℂ→ℂ} (hT : Measurable T) : Integrable (signalDensity μ T g) :=
  (shifted_joint hg μ hT).integral_prod_right
theorem signal_nn {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (μ : Measure ℂ) (T : ℂ→ℂ) (z : ℂ) :
    0≤signalDensity μ T g z := integral_nonneg (fun _ => hg.1 _ (norm_nonneg _))
theorem signal_mass {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {T : ℂ→ℂ} (hT : Measurable T) : (∫ z,signalDensity μ T g z)=∫ z : ℂ,noise g z := by
  unfold signalDensity
  rw [integral_integral_swap (f:=fun z u => noise g (z-T u)) (shifted_joint hg μ hT).swap]
  have eq (u : ℂ) : (∫ z,noise g (z-T u))=∫ z : ℂ,noise g z :=
    integral_add_right_eq_self (μ:=volume) (noise g) (-T u)
  simp_rw [eq];simp

theorem signal_dist_le {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {T U : ℂ→ℂ} (hT : Measurable T) (hU : Measurable U) :
    (∫ z : ℂ,|signalDensity μ T g z-signalDensity μ U g z|) ≤
    ∫ u, dist (shiftLp (noise g) hg.2.2 (T u)) (shiftLp (noise g) hg.2.2 (U u)) ∂μ := by
  let diff (p : ℂ × ℂ) := noise g (p.2-T p.1)-noise g (p.2-U p.1)
  have ti := shifted_joint hg μ hT
  have ui := shifted_joint hg μ hU
  have di : Integrable diff (μ.prod volume) := ti.sub ui
  have hf : Integrable (noise g) := hg.2.2
  have e (u : ℂ) := shift_dist (noise g) hf (T u) (U u)
  simp_rw [e]
  rw [←integral_integral_swap (f:=fun z u => |diff (u,z)|) di.abs.swap]
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) di.abs.integral_prod_right
  filter_upwards [ti.prod_left_ae,ui.prod_left_ae] with z tz uz
  unfold signalDensity;rw [←integral_sub tz uz];exact norm_integral_le_integral_norm (μ:=μ) (fun u : ℂ => noise g (z-T u)-noise g (z-U u))
theorem hinge_abs_sub (b x y : ℝ) : |hinge b x-hinge b y|≤|x-y| := by
  simpa only [hinge,sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-b) (y-b) 0
theorem hinge_int {f : ℂ→ℝ} (hf : Integrable f) (hn : ∀ x,0≤f x) {b : ℝ} (hb : 0≤b) :
    Integrable (fun x => hinge b (f x)) := by
  apply hf.mono' ((hf.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
  apply ae_of_all;intro x;rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ hb) (hn x)
theorem hinge_dist_le {f k : ℂ→ℝ} (hf : Integrable f) (hk : Integrable k) (hf₀ : ∀ z,0≤f z) (hk₀ : ∀ z,0≤k z)
    {b : ℝ} (hb : 0≤b) : |(∫ z,hinge b (f z))-(∫ z,hinge b (k z))|≤∫ z,|f z-k z| := by
  rw [←integral_sub (hinge_int hf hf₀ hb) (hinge_int hk hk₀ hb)]
  rw [←Real.norm_eq_abs];apply (norm_integral_le_integral_norm _).trans
  exact integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (hf.sub hk).abs <| ae_of_all _ (fun z => hinge_abs_sub b _ _)

theorem signal_hinge_limit {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {T : ℂ→ℂ} {Tn : ℕ→ℂ→ℂ} (hT : Measurable T) (hTn : ∀ n,Measurable (Tn n))
    (lim : ∀ u,Tendsto (fun n => Tn n u) atTop (𝓝 (T u))) {b : ℝ} (hb : 0≤b) :
    Tendsto (fun n => ∫ z,hinge b (signalDensity μ (Tn n) g z)) atTop (𝓝 (∫ z,hinge b (signalDensity μ T g z))) := by
  let l := shiftLp (noise g) hg.2.2
  have lc : Continuous l := shiftLp_cont (noise g) hg.2.2
  have cm : Continuous (fun p : ℂ × ℂ => dist (l p.1) (l p.2)) := (lc.comp continuous_fst).dist (lc.comp continuous_snd)
  have bound : Tendsto (fun n => ∫ u,dist (l (Tn n u)) (l (T u)) ∂μ) atTop (𝓝 0) := by
    have a := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun n u => dist (l (Tn n u)) (l (T u))) (f:=fun _ => (0:ℝ)) (fun _ => 2*‖hg.2.2.toL1 (noise g)‖)
      (fun n => (cm.measurable.comp ((hTn n).prodMk hT)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (fun u => by rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg];apply shift_dist_le))
      (ae_of_all _ (fun u => by simpa using ((lc.continuousAt.tendsto.comp (lim u)).dist (tendsto_const_nhds (x:=l (T u))))))
    simpa using a
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ bound
  intro n;rw [Real.dist_eq];apply (hinge_dist_le (signal_int hg μ (hTn n)) (signal_int hg μ hT) (signal_nn hg μ _) (signal_nn hg μ _) hb).trans
  exact signal_dist_le hg μ (hTn n) hT
end RadialMixture
end

section
namespace RadialMixture
open Set MeasureTheory Filter Finset
open scoped Topology ENNReal
def weightOf (μ : Measure ℂ) (s : SimpleFunc ℂ ℂ) (i : ℂ) := μ.real (s ⁻¹' {i})
theorem finite_signal (μ : Measure ℂ) [IsProbabilityMeasure μ] (s : SimpleFunc ℂ ℂ) (T : ℂ→ℂ) (g : ℝ→ℝ) (z : ℂ) :
    signalDensity μ (T ∘ s) g z=profileSum s.range T (fun i r => weightOf μ s i*g r) z := by
  classical
  unfold signalDensity
  have point (u : ℂ) : noise g (z-(T ∘ s) u) = ∑ i∈s.range,(s ⁻¹' {i}).indicator (fun _ => noise g (z-T i)) u := by
    rw [Finset.sum_eq_single (s u)]
    · simp
    · intro i hi hn
      exact Set.indicator_of_notMem (show u∉s ⁻¹' {i} from Ne.symm hn) _
    · exact fun hn => False.elim (hn (s.mem_range_self u))
  simp_rw [point]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (s.measurableSet_fiber i))]
  simp only [integral_indicator_const _ (s.measurableSet_fiber _),weightOf,profileSum,noise,smul_eq_mul]
theorem weighted_profile {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) {c : ℝ} (hc : 0≤c) : IsRadialProfile (fun r => c*g r) ℂ :=
  ⟨fun r hr => mul_nonneg hc (hg.1 r hr),fun _ hu _ hv h => mul_le_mul_of_nonneg_left (hg.2.1 hu hv h) hc,hg.2.2.const_mul c⟩
theorem simple_signal_dom {T : ℂ→ℂ} (finite : ∀ S : Finset ℂ,BallHingeDominates S id T)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (s : SimpleFunc ℂ ℂ) {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) :
    Majorizes (signalDensity μ s g) (signalDensity μ (T ∘ s) g) := by
  have h := profiles_of_ball_hinges (finite s.range) (g:=fun i r => weightOf μ s i*g r) (fun i _ => weighted_profile hg measureReal_nonneg)
  change Majorizes (signalDensity μ (id ∘ s) g) _
  simp only [funext (finite_signal μ s id g),funext (finite_signal μ s T g)]
  exact h

/-- Common radial noise, an arbitrary planar signal law, and a continuous transformation whose
finite configurations satisfy the weighted-ball inequalities. -/
theorem arbitrary_signal_of_ball_hinges {T : ℂ→ℂ} (hT : Continuous T) (finite : ∀ S : Finset ℂ,BallHingeDominates S id T)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) :
    Majorizes (signalDensity μ id g) (signalDensity μ T g) := by
  constructor
  · exact (signal_mass hg μ measurable_id).trans (signal_mass hg μ hT.measurable).symm
  · intro b hb
    let s (n : ℕ) := SimpleFunc.approxOn id measurable_id (Set.univ : Set ℂ) 0 (Set.mem_univ _) n
    have lim (u : ℂ) : Tendsto (fun n => s n u) atTop (𝓝 u) :=
      SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ _) (by simp)
    have hl := signal_hinge_limit hg μ (T:=id) (Tn:=fun n => s n) measurable_id (fun n => (s n).measurable) lim hb
    have hr := signal_hinge_limit hg μ (T:=T) (Tn:=fun n => T ∘ s n) hT.measurable (fun n => hT.measurable.comp (s n).measurable) (fun u => hT.continuousAt.tendsto.comp (lim u)) hb
    exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall (fun n => (simple_signal_dom finite μ (s n) hg).2 b hb))
end RadialMixture
end

section
namespace RadialMixture
open MeasureTheory Set Filter
open scoped ENNReal Topology

def noiseLaw (g : ℝ→ℝ) : Measure ℂ := volume.withDensity (fun z : ℂ => ENNReal.ofReal (noise g z))
theorem noiseLaw_prob {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (hmass : (∫ z : ℂ,noise g z)=1) : IsProbabilityMeasure (noiseLaw g) := by
  have hI : Integrable (noise g) := hg.2.2
  constructor
  rw [noiseLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun z => hg.1 _ (norm_nonneg z))),hmass,ENNReal.ofReal_one]

/-- The mixture formula is the actual density after adding independent radial noise. -/
theorem independent_output_density (μ : Measure ℂ) [IsProbabilityMeasure μ] {T : ℂ→ℂ} (hT : Measurable T)
    {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (hmass : (∫ z : ℂ,noise g z)=1) :
    (μ.prod (noiseLaw g)).map (fun p : ℂ × ℂ => T p.1+p.2) =
     volume.withDensity (fun z : ℂ => ENNReal.ofReal (signalDensity μ T g z)) := by
  letI := noiseLaw_prob hg hmass
  ext S hS
  have hmap : Measurable (fun p : ℂ × ℂ => T p.1+p.2) := (hT.comp measurable_fst).add measurable_snd
  rw [Measure.map_apply hmap hS,Measure.prod_apply (hmap hS),withDensity_apply _ hS]
  let k (u z : ℂ) := ENNReal.ofReal (noise g (z-T u))
  have km : Measurable (fun p : ℂ × ℂ => k p.2 p.1) :=
    (noise_meas hg).ennreal_ofReal.comp (measurable_fst.sub (hT.comp measurable_snd))
  have e : (fun z => ENNReal.ofReal (signalDensity μ T g z)) =ᵐ[volume.restrict S] fun z => ∫⁻ u,k u z ∂μ := by
    apply ae_restrict_of_ae
    filter_upwards [(shifted_joint hg μ hT).prod_left_ae] with z hi
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun u => hg.1 _ (norm_nonneg (z-T u))))
  rw [lintegral_congr_ae e,lintegral_lintegral_swap km.aemeasurable]
  apply lintegral_congr;intro u
  let A : Set ℂ := (fun w : ℂ => T u+w) ⁻¹' S
  have ma : MeasurableSet A := measurable_const_add _ hS
  change noiseLaw g A = _
  rw [noiseLaw,withDensity_apply _ ma,←lintegral_indicator ma,←lintegral_indicator hS]
  let l := S.indicator (k u)
  change _=∫⁻ z,l z
  rw [←lintegral_add_left_eq_self l (T u)]
  apply lintegral_congr;intro w
  by_cases h : T u+w∈S
  · have ha : w∈A := h
    simp only [ha,Set.indicator_of_mem,l,h,k,add_sub_cancel_left]
  · have ha : w∉A := h
    unfold l;rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem h]

/-- The densities being compared are the laws of the independent-noise samples before and
after the contraction, even when the original signal has no density. -/
theorem planar_independent_of_ball_hinges {T : ℂ→ℂ} (hT : LipschitzWith 1 T)
    (finite : ∀ S : Finset ℂ,BallHingeDominates S id T) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (hmass : (∫ z : ℂ,noise g z)=1) :
    IsProbabilityMeasure (noiseLaw g) ∧
    (μ.prod (noiseLaw g)).map (fun p : ℂ × ℂ => p.1+p.2) =
      volume.withDensity (fun z => ENNReal.ofReal (signalDensity μ id g z)) ∧
    (μ.prod (noiseLaw g)).map (fun p : ℂ × ℂ => T p.1+p.2) =
      volume.withDensity (fun z => ENNReal.ofReal (signalDensity μ T g z)) ∧
    Majorizes (signalDensity μ id g) (signalDensity μ T g) :=
  ⟨noiseLaw_prob hg hmass,independent_output_density μ measurable_id hg hmass,
    independent_output_density μ hT.continuous.measurable hg hmass,
    arbitrary_signal_of_ball_hinges hT.continuous finite μ hg⟩
end RadialMixture
end

section
namespace RadialMixture
open Finset Set MeasureTheory Filter Real
open scoped Topology InnerProductSpace
variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem ContractingMotion.analytic_piece (S : Finset ι) (p : ℝ→ι→F) (a b : ℝ) (hab : a≤b)
    (cont : ∀ i, ContinuousOn (fun t => p t i) (Set.Icc a b))
    (analytic : ∀ i, AnalyticOnNhd ℝ (fun t => p t i) (Set.Ioo a b))
    (contract : ∀ i∈S,∀ j∈S, AntitoneOn (fun t => dist (p t i) (p t j)) (Set.Icc a b)) :
    ContractingMotion S (p a) (p b) := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact .refl _
  let s := fun t => a+(b-a)*sigmoid t
  have inside (t) : s t∈Set.Ioo a b := by
    dsimp [s]; constructor
    · linarith [mul_pos (sub_pos.mpr hab') (sigmoid_pos t)]
    · have := mul_lt_mul_of_pos_left (sigmoid_lt_one t) (sub_pos.mpr hab'); linarith
  have hs : Monotone s := fun x y hxy => add_le_add le_rfl (mul_le_mul_of_nonneg_left (sigmoid_strictMono.monotone hxy) (sub_nonneg.mpr hab))
  have sm (i) : ContDiff ℝ 1 (fun t => p (s t) i) := by
    apply contDiff_iff_contDiffAt.mpr; intro t
    exact ((analytic i _ (inside t)).contDiffAt (n:=1)).comp t (by dsimp [s]; exact contDiffAt_const.add (contDiffAt_const.mul ((contDiff_sigmoid.of_le (by simp)).contDiffAt)))
  let A := fun n : ℕ => p (s (-(n:ℝ)))
  let B := fun n : ℕ => p (s (n:ℝ))
  have K (n : ℕ) : ContractingMotion S (A n) (B n) := .piece (fun t => p (s t)) (-(n:ℝ)) (n:ℝ) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) sm
      (fun i hi j hj t _ u _ htu => contract i hi j hj (Set.Ioo_subset_Icc_self (inside t)) (Set.Ioo_subset_Icc_self (inside u)) (hs htu))
  have l0 : Tendsto (fun n : ℕ => s (-(n:ℝ))) atTop (𝓝 a) := by
    simpa only [s,Function.comp_def,mul_zero,add_zero] using! (tendsto_sigmoid_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul (b-a) |>.const_add a
  have l1 : Tendsto (fun n : ℕ => s (n:ℝ)) atTop (𝓝 b) := by
    simpa only [s,Function.comp_def,mul_one,add_sub_cancel] using! (tendsto_sigmoid_atTop.comp tendsto_natCast_atTop_atTop).const_mul (b-a) |>.const_add a
  exact .limit (p a) (p b) A B K (fun i => (cont i a ⟨le_rfl,hab⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨l0,Eventually.of_forall fun _ => Set.Ioo_subset_Icc_self (inside _)⟩))
    (fun i => (cont i b ⟨hab,le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨l1,Eventually.of_forall fun _ => Set.Ioo_subset_Icc_self (inside _)⟩))

/-- A finite concatenation of arcs analytic in the interior and continuous at their endpoints. -/
inductive AnalyticMotion (S : Finset ι) : (ι→F) → (ι→F) → Prop
  | refl (p) : AnalyticMotion S p p
  | piece (p : ℝ→ι→F) (a b : ℝ) (hab : a≤b)
      (cont : ∀ i, ContinuousOn (fun t => p t i) (Set.Icc a b))
      (analytic : ∀ i, AnalyticOnNhd ℝ (fun t => p t i) (Set.Ioo a b))
      (contract : ∀ i∈S,∀ j∈S, AntitoneOn (fun t => dist (p t i) (p t j)) (Set.Icc a b)) :
      AnalyticMotion S (p a) (p b)
  | trans {x y z} : AnalyticMotion S x y → AnalyticMotion S y z → AnalyticMotion S x z

theorem AnalyticMotion.contracting {S : Finset ι} {x y : ι→F} (motion : AnalyticMotion S x y) :
    ContractingMotion S x y := by
  induction motion with
  | refl => exact .refl _
  | piece p a b hab cont analytic contract => exact .analytic_piece S p a b hab cont analytic contract
  | trans _ _ A B => exact A.trans B

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] [FiniteDimensional ℝ E] [DecidableEq ι]

theorem profile_contraction (S : Finset ι) (x y : ι→E) (motion : AnalyticMotion S (embed ∘ x) (embed ∘ y))
    (g : ι→ℝ→ℝ) (hg : ∀ i∈S,IsRadialProfile (g i) E) :
    Majorizes (profileSum S x g) (profileSum S y g) :=
  profiles_of_ball_hinges (ball_hinges_of_motion S x y motion.contracting) hg

theorem planar_profiles (S : Finset ι) (x y : ι→ℂ)
    (contract : ∀ i∈S,∀ j∈S, dist (y i) (y j)≤dist (x i) (x j))
    (g : ι→ℝ→ℝ) (hg : ∀ i∈S,IsRadialProfile (g i) ℂ) :
    Majorizes (profileSum S x g) (profileSum S y g) :=
  profiles_of_ball_hinges (ball_hinges_of_motion S x y (planar_motion S x y contract)) hg

theorem planar_independent (T : ℂ→ℂ) (hT : LipschitzWith 1 T) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {g : ℝ→ℝ} (hg : IsRadialProfile g ℂ) (hmass : (∫ z : ℂ, noise g z)=1) :
    IsProbabilityMeasure (noiseLaw g) ∧
    (μ.prod (noiseLaw g)).map (fun p : ℂ × ℂ => p.1+p.2) = volume.withDensity (fun z => ENNReal.ofReal (signalDensity μ id g z)) ∧
    (μ.prod (noiseLaw g)).map (fun p : ℂ × ℂ => T p.1+p.2) = volume.withDensity (fun z => ENNReal.ofReal (signalDensity μ T g z)) ∧
    Majorizes (signalDensity μ id g) (signalDensity μ T g) :=
  planar_independent_of_ball_hinges hT (fun S => ball_hinges_of_motion S id T (planar_motion S id T fun i _ j _ => by simpa using hT.dist_le_mul i j)) μ hg hmass

end RadialMixture
end

section
namespace RadialMixture
open Finset Metric MeasureTheory Set Filter
variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

theorem coverage_insert_pair (A : Finset ι) (i j : ι) (P : ι→Prop) [DecidablePred P]
    (hiA : i∉A) (hjA : j∉A) (big : Prop) [Decidable big]
    (other : ∀ k, k≠i → k≠j → (P k ↔ big ∧ k∈A)) :
    (univ.filter P)=
        (if P i then {i} else ∅) ∪ (if P j then {j} else ∅) ∪ (if big then A else ∅) :=
by
  classical
  ext k
  by_cases ki : k=i
  · subst k;by_cases pi : P i
    · simp [pi]
    · simp [pi]; aesop
  by_cases kj : k=j
  · subst k;by_cases pj : P j
    · simp [pj]
    · simp [pj];aesop
  have eq := other k ki kj
  by_cases hi : P i <;> by_cases hj : P j <;> by_cases ba : big <;> simp [hi,hj,ba,ki,kj,eq]

/-- The inequality for straight collapses alone forces every mixed difference. The other
labels stay present with radius zero at the origin, a volume-null singleton. -/
theorem supermodular_of_collapse_test (μ : Measure E) [μ.IsAddHaarMeasure] (H : Finset ι→ℝ)
    (h0 : H ∅=0)
    (test : ∀ (x : ι→E) (r : ι→ℝ), (∀ k,0≤r k) →
      (∫ z : E,H (univ.filter (fun k => dist z (x k)≤r k)) ∂μ) ≤
      ∫ z : E,H (univ.filter (fun k => dist z 0≤r k)) ∂μ) : Supermodular H := by
  classical
  intro A i j ne hi hj
  obtain ⟨w,hw⟩ := exists_ne (0:E)
  let a : ℝ := ‖w‖/3
  let R : ℝ := ‖w‖+a
  have ha : 0<a := div_pos (norm_pos_iff.mpr hw) (by norm_num)
  have ar : a≤R := by dsimp [R];linarith [norm_nonneg w]
  let r (k : ι) := if k∈A then R else if k=i ∨ k=j then a else 0
  let x (k : ι) := if k=i then w else 0
  have hr (k : ι) : 0≤r k := by dsimp [r];split_ifs <;> linarith
  let inside := closedBall (0:E) R
  let left := closedBall w a
  let right := closedBall (0:E) a
  have Lbig {z : E} (h : z∈left) : z∈inside := by
    change dist z 0≤R; change dist z w≤a at h
    have := dist_triangle z w 0;simp only [dist_zero_right] at this ⊢;dsimp [R];linarith
  have Rbig {z : E} (h : z∈right) : z∈inside := h.trans ar
  have apart {z : E} (h : z∈left) : z∉right := by
    intro hy;change dist z w≤a at h;change dist z 0≤a at hy
    have t := dist_triangle w z 0
    rw [dist_zero_right,dist_comm w z] at t
    dsimp [a] at *;linarith [norm_pos_iff.mpr hw]
  let term (B : Set E) (c : ℝ) := B.indicator (fun _ : E => c)
  let base := term inside (H A)
  let singleI := term left (H (insert i A)-H A)
  let singleJ := term right (H (insert j A)-H A)
  let together := term right (H (insert i (insert j A))-H A)
  have cover (z v : E) (hz : z≠0) :
      univ.filter (fun k : ι => dist z (if k=i then v else 0)≤r k) =
      (if dist z v≤a then {i} else ∅) ∪
      (if dist z 0≤a then {j} else ∅) ∪ (if z∈inside then A else ∅) := by
    have other (k : ι) (ki : k≠i) (kj : k≠j) :
        dist z (if k=i then v else 0)≤r k ↔ z∈inside ∧ k∈A := by
      by_cases mem : k∈A
      · simp [ki,r,mem,inside,Metric.mem_closedBall]
      · simp [ki,kj,r,mem,hz]
    have h := coverage_insert_pair A i j (fun k => dist z (if k=i then v else 0)≤r k) hi hj (z∈inside) other
    simpa only [if_pos rfl,if_neg ne.symm,r,if_neg hi,if_neg hj,or_true,true_or,ite_true] using h
  have old (z : E) (hz : z≠0) :
      H (univ.filter (fun k => dist z (x k)≤r k))=base z+singleI z+singleJ z := by
    rw [show (univ.filter (fun k => dist z (x k)≤r k))=_ from cover z w hz]
    change H ((if z∈left then {i} else ∅) ∪ (if z∈right then {j} else ∅) ∪ (if z∈inside then A else ∅))=_
    by_cases hl : z∈left
    · simp [hl,apart hl,Lbig hl,base,singleI,singleJ,term]
    · by_cases hy : z∈right
      · simp [hl,hy,Rbig hy,base,singleI,singleJ,term]
      · by_cases hb : z∈inside <;> simp [hl,hy,hb,base,singleI,singleJ,term,h0]
  have new (z : E) (hz : z≠0) :
      H (univ.filter (fun k : ι => dist z 0≤r k))=base z+together z := by
    have h := cover z 0 hz
    simp only [ite_self] at h
    rw [h]
    change H ((if z∈right then {i} else ∅) ∪ (if z∈right then {j} else ∅) ∪ (if z∈inside then A else ∅))=_
    by_cases hy : z∈right
    · simp [hy,Rbig hy,base,together,term,Finset.union_assoc]
    · by_cases hb : z∈inside <;> simp [hy,hb,base,together,term,h0]
  have hterm (p : E) (s c : ℝ) : Integrable (term (closedBall p s) c) μ := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact integrableOn_const measure_closedBall_lt_top.ne
  have eval (p : E) (s c : ℝ) : (∫ z,term (closedBall p s) c z ∂μ)=μ.real (closedBall p s)*c :=
    integral_indicator_const _ measurableSet_closedBall
  have ib : Integrable base μ := hterm 0 R _
  have ii : Integrable singleI μ := hterm w a _
  have ij : Integrable singleJ μ := hterm 0 a _
  have it : Integrable together μ := hterm 0 a _
  have sum : Integrable (fun z => base z+singleI z) μ := ib.add ii
  have sub := test x r hr
  rw [integral_congr_ae (Filter.Eventually.mono (μ.ae_ne 0) old),integral_congr_ae (Filter.Eventually.mono (μ.ae_ne 0) new),
    integral_add sum ij,integral_add ib ii,integral_add ib it] at sub
  simp only [base,singleI,singleJ,together,left,right,inside,eval] at sub
  have volEq : μ.real (closedBall w a)=μ.real (closedBall (0:E) a) := by
    rw [Measure.addHaar_real_closedBall μ w ha.le,Measure.addHaar_real_closedBall μ 0 ha.le]
  rw [volEq] at sub
  have pos : 0<μ.real (closedBall (0:E) a) := ENNReal.toReal_pos (measure_closedBall_pos μ _ ha).ne' measure_closedBall_lt_top.ne
  exact nonneg_of_mul_nonneg_left (by linarith : 0≤(H (insert i (insert j A))-H (insert i A)-H (insert j A)+H A)*μ.real (closedBall (0:E) a)) pos
end RadialMixture
end

section
namespace RadialMixture
open Finset Set MeasureTheory Real
open scoped InnerProductSpace
variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

theorem analytic_collapse (S : Finset ι) (x : ι→E) :
    AnalyticMotion S (embed ∘ x) (embed ∘ (fun _ : ι => (0:E))) := by
  let P (t : ℝ) (i : ι) := (1-t) • embed (x i)
  have analytic (i) : AnalyticOnNhd ℝ (fun t => P t i) (Set.Ioo 0 1) := by
    intro t _; dsimp [P]; fun_prop
  have cont (i) : Continuous (fun t => P t i) := by dsimp [P]; fun_prop
  have anti (i j) : AntitoneOn (fun t => dist (P t i) (P t j)) (Set.Icc 0 1) := by
    intro t ht u hu h
    simp only [P,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg (sub_nonneg.mpr hu.2)]
    gcongr
  have m := AnalyticMotion.piece (S:=S) P 0 1 zero_le_one (fun i => (cont i).continuousOn) analytic (fun i _ j _ => anti i j)
  have left : P 0 = embed ∘ x := by ext1 i; simp [P]
  have right : P 1 = embed ∘ (fun _ : ι => (0:E)) := by funext i; simp [P,embed]; rfl
  rwa [left,right] at m

theorem analytic_supermodular_iff (μ : Measure E) [μ.IsAddHaarMeasure] (H : Finset ι→ℝ) (h0 : H ∅=0) :
    Supermodular H ↔ ∀ (x y : ι→E), AnalyticMotion univ (embed ∘ x) (embed ∘ y) →
      ∀ r : ι→ℝ, (∀ i,0≤r i) → ballFunctional μ r x univ H ≤ ballFunctional μ r y univ H := by
  refine ⟨fun h x y motion r hr => supermodular_balls μ univ x y motion.contracting r hr H h0 h,?_⟩
  intro every
  apply supermodular_of_collapse_test μ H h0
  intro x r hr
  exact every x (fun _ => 0) (analytic_collapse univ x) r hr

end RadialMixture
end
