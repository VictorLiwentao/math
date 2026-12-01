module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace WetHull.Shell
open Filter Finset Real
open scoped Topology
def radius (k : ℕ) : ℝ := 4^(k+1)
def weight (k : ℕ) : ℝ := 1/(k+1).factorial
theorem radius_four (k : ℕ) : 4≤radius k := by
  unfold radius; rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n:=k)]
theorem radius_next (k : ℕ) : radius (k+1)=4*radius k := by unfold radius;rw [pow_succ];ring
theorem radius_mono : Monotone radius := monotone_nat_of_le_succ fun k => by rw [radius_next];linarith [radius_four k]
theorem radius_cofinal (k : ℕ) : (k:ℝ)<radius k := by
  induction k with
  | zero => norm_num [radius]
  | succ k ih => rw [radius_next,Nat.cast_succ]; linarith [radius_four k]
theorem weight_pos (k : ℕ) : 0<weight k := by unfold weight; positivity
theorem weight_ratio (k : ℕ) : (k+2:ℝ)*weight (k+1)=weight k := by
  unfold weight;rw [Nat.factorial_succ (k+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one];field_simp;push_cast;ring
theorem weight_halving (k : ℕ) : weight (k+1)≤(1/2)*weight k := by
  nlinarith [weight_ratio k,mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) (weight_pos (k+1)).le]
theorem weight_geometric (k n : ℕ) : weight (n+k)≤weight k*(1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,pow_succ]
    exact (weight_halving _).trans (by linarith)
theorem weight_summable : Summable weight := by
  apply Summable.of_nonneg_of_le (fun n => (weight_pos n).le) (fun n => by simpa only [Nat.add_zero] using weight_geometric 0 n)
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left _
theorem weight_tail (k : ℕ) : (∑' n : ℕ,weight (n+k))≤2*weight k := by
  have b := Summable.tsum_le_tsum (fun n => weight_geometric k n) ((summable_nat_add_iff k).mpr weight_summable)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (weight k))
  rw [tsum_mul_left,tsum_geometric_of_abs_lt_one (by norm_num : |(1:ℝ)/2|<1)] at b
  convert b using 1 <;> ring
theorem moment_summable (m : ℕ) : Summable (fun k => weight k*(3*radius k)^m) := by
  have base := (Real.summable_pow_div_factorial ((4:ℝ)^m)).mul_left ((12:ℝ)^m)
  apply Summable.of_nonneg_of_le (fun k => by positivity [weight_pos k,(radius_four k)]) (fun k => ?_) base
  have p : 0<(k.factorial:ℝ) := by positivity
  have q : (k.factorial:ℝ)≤((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have eq : (3*radius k)^m=12^m*(4^m)^k := by
    rw [radius,pow_succ,show (3:ℝ)*(4^k*4)=12*4^k by ring,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm k m]
  rw [eq,weight]
  rw [←mul_div_assoc,one_div,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (by positivity) p q

theorem survival_exp {a : ℝ} (ha : 0≤a) (small : a≤1/2) (n : ℕ) :
    Real.exp (-2*a*n) ≤ (1-a)^n := by
  have p : 0<1-a := by linarith
  have h := Real.one_sub_inv_le_log_of_pos p
  have inv : (1-a)⁻¹≤1+2*a := by
    rw [inv_le_iff_one_le_mul₀ p]; nlinarith [mul_nonneg ha (sub_nonneg.mpr small)]
  have l : -2*a≤Real.log (1-a) := by linarith
  rw [←Real.exp_log (pow_pos p n),Real.log_pow]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) (sub_nonneg.mpr l)])
end WetHull.Shell
