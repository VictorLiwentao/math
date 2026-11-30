module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section

section
namespace BlockForest
open Finset Filter Set
open scoped Topology

/-- Coefficient of a root block with k+1 other vertices, with labelled
symmetry factor 1/(k+1)!. A single edge supplies the first coefficient. -/
structure Weights where
  a : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ a k
  edge : a 0 = 1

def polynomial (B : Weights) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ range n, B.a k * t^(k+1)

theorem poly_nonneg (B : Weights) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ polynomial B n t :=
  Finset.sum_nonneg fun k _ => mul_nonneg (B.nonneg k) (pow_nonneg ht _)

theorem poly_depth (B : Weights) {n m : ℕ} (h : n ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    polynomial B n t ≤ polynomial B m t :=
  Finset.sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => mul_nonneg (B.nonneg k) (pow_nonneg ht _))

theorem poly_mono (B : Weights) (n : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    polynomial B n t ≤ polynomial B n u :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu _) (B.nonneg k)

theorem poly_cont (B : Weights) (n : ℕ) : Continuous (polynomial B n) := by
  unfold polynomial
  fun_prop

theorem poly_ratio (B : Weights) (n : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    u * polynomial B n t ≤ t * polynomial B n u := by
  unfold polynomial
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu k)
    (mul_nonneg (mul_nonneg (B.nonneg k) ht) (ht.trans hu))
  simpa only [pow_succ] using (by convert h using 1 <;> ring : u * (B.a k * (t ^ k * t)) ≤ t * (B.a k * (u ^ k * u)))

/-- The finite-height rooted assembly. Its root supports an unordered labelled
set of incident pointed blocks. At stage n+1 every block has at most n
other vertices and each attachment is an assembly from stage n. -/
def tower (B : Weights) (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => z * Real.exp (polynomial B n (tower B z n))

theorem tower_nonneg (B : Weights) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ tower B z n := by
  cases n with
  | zero => rfl
  | succ _ => exact mul_nonneg hz (Real.exp_pos _).le

theorem tower_depth (B : Weights) {z : ℝ} (hz : 0 ≤ z) : Monotone (tower B z) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact tower_nonneg B hz 1
  | succ n ih =>
    change z * Real.exp _ ≤ z * Real.exp _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((poly_mono B n (tower_nonneg B hz n) ih).trans
      (poly_depth B (Nat.le_succ n) (tower_nonneg B hz _)))) hz

theorem tower_mono (B : Weights) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) (n : ℕ) :
    tower B r n ≤ tower B s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact mul_le_mul hs (Real.exp_le_exp.mpr (poly_mono B n (tower_nonneg B hr _) ih)) (Real.exp_pos _).le (hr.trans hs)

theorem tower_cont (B : Weights) (n : ℕ) : Continuous (fun z => tower B z n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_id.mul (Real.continuous_exp.comp ((poly_cont B n).comp ih))

def FiniteAt (B : Weights) (z : ℝ) := BddAbove (Set.range (tower B z))

/-- Rooted generating function, summing trees of all finite heights. -/
def rooted (B : Weights) (z : ℝ) := ⨆ n, tower B z n

theorem tower_le (B : Weights) {z : ℝ} (hz : FiniteAt B z) (n : ℕ) : tower B z n ≤ rooted B z :=
  le_ciSup hz n

theorem root_le (B : Weights) {z t : ℝ} (h : ∀ n, tower B z n ≤ t) : rooted B z ≤ t := ciSup_le h

theorem root_lower (B : Weights) {z : ℝ} (h : FiniteAt B z) : z ≤ rooted B z := by
  simpa [tower, polynomial] using tower_le B h 1

theorem finite_down (B : Weights) {z w : ℝ} (hz : 0 ≤ z) (hw : z ≤ w) (hs : FiniteAt B w) :
    FiniteAt B z := by
  obtain ⟨t, ht⟩ := hs
  exact ⟨t, by rintro _ ⟨n, rfl⟩; exact (tower_mono B hz hw n).trans (ht ⟨n,rfl⟩)⟩

theorem root_mono (B : Weights) {z w : ℝ} (hz : 0 ≤ z) (hw : z ≤ w) (hs : FiniteAt B w) :
    rooted B z ≤ rooted B w := root_le B fun n => (tower_mono B hz hw n).trans (tower_le B hs _)

theorem tower_tendsto (B : Weights) {z : ℝ} (hz : 0 ≤ z) (h : FiniteAt B z) :
    Tendsto (tower B z) atTop (𝓝 (rooted B z)) := tendsto_atTop_ciSup (tower_depth B hz) h

theorem partial_fixed (B : Weights) {z : ℝ} (hz : 0 ≤ z) (h : FiniteAt B z) (n : ℕ) :
    z * Real.exp (polynomial B n (rooted B z)) ≤ rooted B z := by
  apply le_of_tendsto ((continuous_const.mul (Real.continuous_exp.comp (poly_cont B n))).continuousAt.tendsto.comp
    (tower_tendsto B hz h))
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (poly_depth B hk (tower_nonneg B hz k))) hz).trans (tower_le B h (k+1))

def rootLog (B : Weights) (z : ℝ) := Real.log (rooted B z / z)

theorem root_eq (B : Weights) {z : ℝ} (hz : 0 < z) (h : FiniteAt B z) :
    rooted B z = z * Real.exp (rootLog B z) := by
  rw [rootLog, Real.exp_log (div_pos (hz.trans_le (root_lower B h)) hz)]
  field_simp

theorem poly_le_log (B : Weights) {z : ℝ} (hz : 0 < z) (h : FiniteAt B z) (n : ℕ) :
    polynomial B n (rooted B z) ≤ rootLog B z := by
  have le := (partial_fixed B hz.le h n).trans_eq (root_eq B hz h)
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_left le hz)

theorem log_le (B : Weights) {z c : ℝ} (hz : 0 < z) (h : FiniteAt B z)
    (bound : ∀ n, polynomial B n (rooted B z) ≤ c) : rootLog B z ≤ c := by
  have le : rooted B z ≤ z * Real.exp c := by
    apply root_le
    intro n
    cases n with
    | zero => exact mul_nonneg hz.le (Real.exp_pos _).le
    | succ n => exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((poly_mono B n (tower_nonneg B hz.le _) (tower_le B h n)).trans (bound n))) hz.le
  rw [root_eq B hz h] at le
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_left le hz)

theorem root_le_log (B : Weights) {z : ℝ} (hz : 0 < z) (h : FiniteAt B z) :
    rooted B z ≤ rootLog B z := by simpa [polynomial, B.edge] using poly_le_log B hz h 1

end BlockForest
end

section
namespace BlockForest
open Finset Filter Set
open scoped ENNReal Topology

/-- Port zero is the distinguished root of the block. The other k+1 ports
carry their own rooted structures. The single edge counts as a block. -/
structure Library where
  shapes : (k : ℕ) → Finset (SimpleGraph (Fin (k+2)))
  edge : shapes 0 = {⊤}
  blocks : ∀ k, ∀ G ∈ shapes k, G.Connected ∧ ∀ v : Fin (k+2), (G.induce {v}ᶜ).Connected
  invariant : ∀ k, ∀ G ∈ shapes k, ∀ H : SimpleGraph (Fin (k+2)), Nonempty (G ≃g H) → H ∈ shapes k

def weights (L : Library) : Weights where
  a k := ((L.shapes k).card : ℝ)/(k+1).factorial
  nonneg _ := by positivity
  edge := by simp [L.edge]

/-- A labelled assembly written with an ordering of its local SETs.
The reciprocal factorial weights forget these local orderings. The
order of an assembly is its number of graph vertices. -/
structure Family where
  Outcome : Type
  order : Outcome → ℕ
  factor : Outcome → ℝ≥0∞

def weight (A : Family) (z : ℝ≥0∞) (x : A.Outcome) := A.factor x*z^(A.order x)

def mass (A : Family) (z : ℝ≥0∞) := ∑' x, weight A z x

def scaled (a : ℝ≥0∞) (A : Family) : Family where
  Outcome := A.Outcome
  order := A.order
  factor x := a*A.factor x

def joined (A B : Family) : Family where
  Outcome := A.Outcome × B.Outcome
  order p := A.order p.1 + B.order p.2
  factor p := A.factor p.1 * B.factor p.2

def alternatives {ι : Type} (A : ι → Family) : Family where
  Outcome := (i : ι) × (A i).Outcome
  order p := (A p.1).order p.2
  factor p := (A p.1).factor p.2

def unitFamily : Family := ⟨Unit,fun _ => 0,fun _ => 1⟩
def vertex : Family := ⟨Unit,fun _ => 1,fun _ => 1⟩
def void : Family := ⟨Empty,Empty.elim,Empty.elim⟩

def sequence (A : Family) : ℕ → Family
  | 0 => unitFamily
  | n+1 => joined A (sequence A n)

def unordered (A : Family) : Family :=
  alternatives fun m : ℕ => scaled ((m.factorial : ℝ≥0∞)⁻¹) (sequence A m)

def incident (L : Library) (n : ℕ) (A : Family) : Family :=
  alternatives fun k : Fin n => alternatives fun _ : L.shapes k =>
    scaled (((k.val+1).factorial : ℝ≥0∞)⁻¹) (sequence A (k.val+1))

def assemblies (L : Library) : ℕ → Family
  | 0 => void
  | n+1 => joined vertex (unordered (incident L n (assemblies L n)))

theorem mass_scaled (a : ℝ≥0∞) (A : Family) (z) : mass (scaled a A) z=a*mass A z := by
  unfold mass weight scaled
  simp only [mul_assoc,ENNReal.tsum_mul_left]

theorem mass_joined (A B : Family) (z) : mass (joined A B) z = mass A z * mass B z := by
  let d (x : A.Outcome × B.Outcome) := weight A z x.1 * weight B z x.2
  have eq : mass (joined A B) z = ∑' x, d x := by
    apply tsum_congr
    intro x
    dsimp [d,weight,joined]
    rw [pow_add]
    ac_rfl
  rw [eq,ENNReal.tsum_prod']
  simp [d,mass,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

theorem mass_alt {ι : Type} (A : ι→Family) (z) : mass (alternatives A) z = ∑' i,mass (A i) z := by
  unfold mass
  exact ENNReal.tsum_sigma' _

theorem mass_sequence (A : Family) (z) (n) : mass (sequence A n) z=mass A z^n := by
  induction n with
  | zero => simp [mass,weight,sequence,unitFamily,tsum_fintype]
  | succ n ih => rw [sequence,mass_joined,ih,pow_succ']

theorem mass_vertex (z) : mass vertex z=z := by simp [mass,weight,vertex,tsum_fintype]

theorem mass_unordered (A : Family) (z : ℝ≥0∞) {v : ℝ} (hv : 0≤v) (h : mass A z=ENNReal.ofReal v) :
    mass (unordered A) z=ENNReal.ofReal (Real.exp v) := by
  have ha : HasSum (fun m : ℕ => v^m/(m.factorial:ℝ)) (Real.exp v) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp v
  rw [unordered,mass_alt,←ha.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) ha.summable]
  apply tsum_congr
  intro m
  rw [mass_scaled,mass_sequence,h,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow hv]
  simp [ENNReal.ofReal_natCast,div_eq_mul_inv,mul_comm]

theorem mass_incident (L : Library) (n : ℕ) (A : Family) (z : ℝ≥0∞) {v : ℝ} (hv : 0≤v)
    (h : mass A z=ENNReal.ofReal v) :
    mass (incident L n A) z=ENNReal.ofReal (polynomial (weights L) n v) := by
  classical
  rw [incident,mass_alt,polynomial, ←Fin.sum_univ_eq_sum_range,
    ENNReal.ofReal_sum_of_nonneg (fun (k : Fin n) _ => mul_nonneg ((weights L).nonneg k) (pow_nonneg hv (k.val+1))),tsum_fintype]
  apply Finset.sum_congr rfl
  intro k _
  rw [mass_alt,tsum_fintype]
  simp only [mass_scaled,mass_sequence,h,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul ((weights L).nonneg _),ENNReal.ofReal_pow hv]
  change _ = ENNReal.ofReal (((L.shapes k).card:ℝ)/(k.val+1).factorial) * _
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  simp [div_eq_mul_inv,mul_assoc]

/-- The real recursion is exactly the partition sum over actual graph block
choices and all recursive attachment and ordering choices, with each power
of z recording the number of vertices. -/
theorem assembly_enumerator (L : Library) {z : ℝ} (hz : 0≤z) (n : ℕ) :
    mass (assemblies L n) (ENNReal.ofReal z) = ENNReal.ofReal (tower (weights L) z n) := by
  induction n with
  | zero => simp [assemblies,void,mass,tower]
  | succ n ih =>
    rw [assemblies,mass_joined,mass_vertex,
      mass_unordered _ _ (poly_nonneg _ _ (tower_nonneg _ hz _)) (mass_incident L _ _ _ (tower_nonneg _ hz n) ih)]
    exact (ENNReal.ofReal_mul hz).symm

end BlockForest
end

section
namespace BlockForest
open Set Filter MeasureTheory intervalIntegral
open scoped ENNReal Topology

/-- Sum, over representations of fixed order, of the reciprocal symmetry
factors. Multiplication by n! distributes all distinct vertex labels. -/
def coefficient (A : Family) (n : ℕ) : ℝ≥0∞ :=
  ∑' x : {x : A.Outcome // A.order x=n}, A.factor x

theorem mass_coeff (A : Family) (z : ℝ≥0∞) : mass A z = ∑' n,coefficient A n*z^n := by
  let E := Equiv.sigmaFiberEquiv A.order
  unfold mass
  rw [←E.tsum_eq (weight A z), ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  change (∑' x : {x : A.Outcome // A.order x=n}, A.factor x * z ^ A.order x) = _
  rw [coefficient,←ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  rw [x.property]

theorem coeff_finite (L : Library) (h n : ℕ) : coefficient (assemblies L h) n ≠ ∞ := by
  have m := assembly_enumerator L (z:=1) zero_le_one h
  rw [mass_coeff] at m
  simp at m
  exact ENNReal.ne_top_of_tsum_ne_top (m.trans_ne ENNReal.ofReal_ne_top) n

theorem coeff_sum (L : Library) {z : ℝ} (hz : 0 ≤ z) (h : ℕ) :
    HasSum (fun n => (coefficient (assemblies L h) n).toReal*z^n) (tower (weights L) z h) := by
  have eq := assembly_enumerator L hz h
  rw [mass_coeff] at eq
  have ne := eq.trans_ne ENNReal.ofReal_ne_top
  have hs := ENNReal.hasSum_toReal ne
  rw [←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top ne),eq,ENNReal.toReal_ofReal (tower_nonneg _ hz h)] at hs
  simpa [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hz] using hs

theorem coeff_zero (L : Library) (h : ℕ) : (coefficient (assemblies L h) 0).toReal = 0 := by
  have hs := (coeff_sum L (z:=0) le_rfl h).tsum_eq
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])] at hs
  cases h <;> simpa [tower] using hs

theorem density_series (L : Library) (h : ℕ) {z : ℝ} (hz : 0 < z) :
    HasSum (fun n => (coefficient (assemblies L h) (n+1)).toReal*z^n) (tower (weights L) z h/z) := by
  have series := (hasSum_nat_add_iff' 1).mpr (coeff_sum L hz.le h)
  simp [coeff_zero L] at series
  have div := series.div_const z
  simpa [pow_succ,←mul_assoc,mul_div_cancel_right₀ _ hz.ne'] using div

def unpoint (A : Family) : Family where
  Outcome := A.Outcome
  order := A.order
  factor x := if A.order x=0 then 0 else A.factor x / (A.order x : ℝ≥0∞)

theorem unpoint_zero (A : Family) : coefficient (unpoint A) 0=0 := by
  unfold coefficient
  change (∑' x : {x : A.Outcome // A.order x=0}, if A.order x.val=0 then 0 else A.factor x / ↑(A.order x.val))=0
  rw [tsum_congr (g:=fun _ => 0) (fun x => if_pos x.property),tsum_zero]

theorem unpoint_coeff (A : Family) (n : ℕ) :
    coefficient (unpoint A) (n+1)=coefficient A (n+1)/(n+1 : ℝ≥0∞) := by
  unfold coefficient
  change (∑' x : {x : A.Outcome // A.order x = n+1}, if A.order x.val=0 then 0 else A.factor x / ↑(A.order x.val)) = _
  rw [div_eq_mul_inv,←ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  simp [x.property,div_eq_mul_inv]

def levelIntegral (L : Library) (h : ℕ) (z : ℝ) :=
  ∫ u in 0..z,tower (weights L) u h/u

theorem unpoint_integral (L : Library) (h : ℕ) {z : ℝ} (hz : 0 < z) :
    HasSum (fun n => (coefficient (assemblies L h) (n+1)).toReal * z^(n+1)/(n+1)) (levelIntegral L h z) := by
  let c (n : ℕ) := (coefficient (assemblies L h) (n+1)).toReal
  have nn (n : ℕ) : 0 ≤ c n := ENNReal.toReal_nonneg
  have H : HasSum (fun n : ℕ => ∫ u in 0..z,c n*u^n) (levelIntegral L h z) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => c n*z^n)
    · intro n
      exact (continuous_const.mul (continuous_id.pow n)).aestronglyMeasurable
    · intro n
      exact .of_forall fun u hu => by
        rw [uIoc_of_le hz.le] at hu
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nn n) (pow_nonneg hu.1.le _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2 n) (nn n)
    · exact .of_forall fun _ _ => (density_series L h hz).summable
    · exact intervalIntegrable_const
    · exact .of_forall fun u hu => by
        rw [uIoc_of_le hz.le] at hu
        exact density_series L h hu.1
  convert H using 1
  funext n
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp [c]
  <;> ring

theorem unpoint_mass (L : Library) (h : ℕ) {z : ℝ} (hz : 0 < z) :
    mass (unpoint (assemblies L h)) (ENNReal.ofReal z) = ENNReal.ofReal (levelIntegral L h z) := by
  have H := unpoint_integral L h hz
  rw [mass_coeff,tsum_eq_zero_add' ENNReal.summable,unpoint_zero,zero_mul,zero_add,←H.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) H.summable]
  apply tsum_congr
  intro n
  rw [unpoint_coeff,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow hz.le,ENNReal.ofReal_toReal (coeff_finite L h _)]
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  simp [div_eq_mul_inv]
  <;> ac_rfl

end BlockForest
end

section
namespace BlockForest
open Finset Filter Set
open scoped Topology

/-- At every interior argument, the block activity is below one. This follows
from comparing at a larger convergent argument and the positivity of every
coefficient, without a differentiability assumption at the radius. -/
theorem log_lt_one (B : Weights) {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : FiniteAt B s) :
    rootLog B r < 1 := by
  have fr := finite_down B hr.le hrs.le hs
  have sr : 0 < s := hr.trans hrs
  let t := rooted B r
  let u := rooted B s
  let g := rootLog B r
  let f := rootLog B s
  have ht : 0 < t := hr.trans_le (root_lower B fr)
  have hu : 0 < u := sr.trans_le (root_lower B hs)
  have htu : t ≤ u := root_mono B hr.le hrs.le hs
  have gf : g ≤ f := log_le B hr fr fun n => (poly_mono B n ht.le htu).trans (poly_le_log B sr hs n)
  have tdef : t = r * Real.exp g := root_eq B hr fr
  have udef : u = s * Real.exp f := root_eq B sr hs
  have strict : t < u := by
    rw [tdef, udef]
    exact (mul_lt_mul_of_pos_right hrs (Real.exp_pos g)).trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr gf) sr.le)
  have tg : g ≤ t*f/u := by
    apply log_le B hr fr
    intro n
    apply (le_div_iff₀ hu).2
    calc
      polynomial B n t * u = u * polynomial B n t := mul_comm ..
      _ ≤ t * polynomial B n u := poly_ratio B n ht.le htu
      _ ≤ t * f := mul_le_mul_of_nonneg_left (poly_le_log B sr hs n) ht.le
  have lg : f < Real.log (u/t)+g := by
    change Real.log (u/s) < Real.log (u/t)+Real.log (t/r)
    rw [←Real.log_mul (div_pos hu ht).ne' (div_pos ht hr).ne']
    have eq : (u/t)*(t/r)=u/r := by field_simp
    rw [eq]
    exact Real.log_lt_log (div_pos hu sr) (div_lt_div_of_pos_left hu hr hrs)
  have lf : f < u/t-1+g := lg.trans_le (add_le_add_left (Real.log_le_sub_one_of_pos (div_pos hu ht)) _)
  have half := (le_div_iff₀ hu).mp tg
  have divt : (u/t)*t=u := div_mul_cancel₀ u ht.ne'
  have lt := mul_lt_mul_of_pos_right lf ht
  by_contra! bad
  nlinarith only [lt,half,divt,mul_nonneg (sub_nonneg.mpr strict.le) (sub_nonneg.mpr bad)]

theorem activity_bound (B : Weights) {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : FiniteAt B s) :
    r ≤ 1 / Real.exp 1 := by
  have fr := finite_down B hr.le hrs.le hs
  have gr := root_le_log B hr fr
  have rt := root_eq B hr fr
  have he : rootLog B r ≤ Real.exp (rootLog B r - 1) := by linarith [Real.add_one_le_exp (rootLog B r - 1)]
  rw [Real.exp_sub] at he
  have cmp := gr.trans he
  rw [rt] at cmp
  have mul := (le_div_iff₀ (Real.exp_pos 1)).mp cmp
  rw [le_div_iff₀ (Real.exp_pos 1)]
  exact (mul_le_mul_iff_left₀ (Real.exp_pos (rootLog B r))).mp (by nlinarith only [mul])

end BlockForest

namespace BlockForest
open Filter Set
open scoped Topology

def region (B : Weights) := {z : ℝ | 0 ≤ z ∧ FiniteAt B z}

def radius (B : Weights) := sSup (region B)

theorem finite_zero (B : Weights) : FiniteAt B 0 := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  cases n <;> simp [tower]

theorem region_nonempty (B : Weights) : (region B).Nonempty := ⟨0, le_rfl, finite_zero B⟩

theorem region_bound (B : Weights) {s : ℝ} (hs : s ∈ region B) : s ≤ 1 / Real.exp 1 := by
  by_contra! bad
  obtain ⟨r,hr,hrs⟩ := exists_between bad
  exact hr.not_ge (activity_bound B ((by positivity : 0 < 1 / Real.exp 1).trans hr) hrs hs.2)

theorem bdd_region (B : Weights) : BddAbove (region B) := ⟨_, fun _ h => region_bound B h⟩

theorem radius_upper (B : Weights) : radius B ≤ 1 / Real.exp 1 :=
  csSup_le (region_nonempty B) (fun _ h => region_bound B h)

theorem bigger (B : Weights) {r : ℝ} (h : r < radius B) : ∃ s ∈ region B, r < s :=
  exists_lt_of_lt_csSup (region_nonempty B) h

theorem at_radius {R : ℝ} (hR : 0 < R) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ r, 0 < r → r < R → f r ≤ g r) : f R ≤ g R := by
  have incl : Ioo 0 R ⊆ {r | f r ≤ g r} := fun r hr => h r hr.1 hr.2
  have lim := closure_minimal incl (isClosed_le hf hg)
  apply lim
  rw [closure_Ioo hR.ne]
  exact ⟨hR.le,le_rfl⟩

theorem radius_finite (B : Weights) (hr : 0 < radius B) : FiniteAt B (radius B) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n,rfl⟩
  apply at_radius hr (tower_cont B n) continuous_const
  intro r h hR
  obtain ⟨s,hs,hrs⟩ := bigger B hR
  have fr := finite_down B h.le hrs.le hs.2
  exact (tower_le B fr n).trans ((root_le_log B h fr).trans (log_lt_one B h hrs hs.2).le)

theorem root_activity_mono (B : Weights) {r s : ℝ} (hr : 0 < r) (h : r ≤ s) (hs : FiniteAt B s) :
    rootLog B r ≤ rootLog B s := by
  have fr := finite_down B hr.le h hs
  apply log_le B hr fr
  intro k
  exact (poly_mono B k ((root_lower B fr).trans' hr.le) (root_mono B hr.le h hs)).trans
    (poly_le_log B (hr.trans_le h) hs k)

end BlockForest
end

section
namespace BlockForest
open Filter Set
open scoped Topology

/-- A forest has only the single edge as an admissible block. -/
def forest : Weights where
  a k := if k=0 then 1 else 0
  nonneg k := by split <;> norm_num
  edge := rfl

theorem forest_polynomial (n : ℕ) (t : ℝ) : polynomial forest (n+1) t = t := by
  simp [polynomial,forest,ite_mul,Finset.sum_ite_eq']

theorem forest_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : polynomial forest n t ≤ t := by
  cases n with
  | zero => simpa [polynomial] using ht
  | succ n => exact (forest_polynomial n t).le

/-- A finite bound on the tree iteration follows from any supersolution. -/
theorem forest_supersol {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (h : z*Real.exp t ≤ t) (n : ℕ) :
    tower forest z n ≤ t := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((forest_le n (tower_nonneg forest hz n)).trans ih)) hz).trans h

theorem forest_finite {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1/Real.exp 1) : FiniteAt forest z := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact forest_supersol hz zero_le_one ((le_div_iff₀ (Real.exp_pos _)).mp h) n

theorem forest_radius : radius forest = 1/Real.exp 1 := by
  apply (radius_upper forest).antisymm
  exact le_csSup (bdd_region forest) ⟨by positivity, forest_finite (by positivity) le_rfl⟩

theorem forest_eq {z : ℝ} (hz : 0 ≤ z) (h : FiniteAt forest z) :
    rooted forest z = z*Real.exp (rooted forest z) := by
  apply le_antisymm
  · apply root_le
    intro n
    cases n with
    | zero => exact mul_nonneg hz (Real.exp_pos _).le
    | succ n =>
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((forest_le n (tower_nonneg forest hz n)).trans
        (tower_le forest h n))) hz
  · simpa [forest_polynomial] using partial_fixed forest hz h 1

theorem exp_tangent (t : ℝ) : Real.exp 1 * t ≤ Real.exp t := by
  have e : t ≤ Real.exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  rw [Real.exp_sub] at e
  simpa [mul_comm] using (le_div_iff₀ (Real.exp_pos 1)).mp e

theorem finite_normalized (B : Weights) {r s x : ℝ} (hr : 0 < r) (hrs : r < s) (hs : FiniteAt B s)
    (hx : x ∈ Icc 0 1) (n : ℕ) :
    tower B (r*x) n ≤ Real.exp 1*r*rooted forest (x/Real.exp 1) := by
  have h0 := hx.1
  have rx := mul_nonneg hr.le h0
  have xr : r*x ≤ r := mul_le_of_le_one_right hr.le hx.2
  have fr := finite_down B hr.le hrs.le hs
  let t := rooted B r
  let g := rootLog B r
  let y := rooted forest (x/Real.exp 1)
  have ht : 0 < t := hr.trans_le (root_lower B fr)
  have gp : 0 ≤ g := ht.le.trans (root_le_log B hr fr)
  have ez := Real.exp_pos (1:ℝ)
  have ff := forest_finite (div_nonneg h0 ez.le) (div_le_div_of_nonneg_right hx.2 ez.le)
  have yp : 0 ≤ y := (div_nonneg h0 ez.le).trans (root_lower forest ff)
  have ye : y = x/Real.exp 1*Real.exp y := forest_eq (div_nonneg h0 ez.le) ff
  have compare (v : ℝ) (hv : 0 ≤ v) (hvt : v ≤ t) (limit : g*v ≤ t*y) (k : ℕ) :
      polynomial B k v ≤ y := by
    have l := poly_ratio B k hv hvt
    have u := mul_le_mul_of_nonneg_left (poly_le_log B hr fr k) hv
    nlinarith only [l,u,limit,ht]
  have tv (k : ℕ) : tower B (r*x) k ≤ t := (tower_mono B rx xr k).trans (tower_le B fr k)
  have bound : ∀ k, g*tower B (r*x) k ≤ t*y := by
    intro k
    induction k with
    | zero => simpa [tower] using mul_nonneg ht.le yp
    | succ k ih =>
      have e := Real.exp_le_exp.mpr (compare _ (tower_nonneg B rx k) (tv k) ih k)
      have p := mul_le_mul_of_nonneg_left e rx
      have q := mul_le_mul_of_nonneg_left p gp
      have tang := exp_tangent g
      have tdef : t = r*Real.exp g := root_eq B hr fr
      calc
        g*tower B (r*x) (k+1) ≤ g*(r*x*Real.exp y) := q
        _ = (Real.exp 1*g)*r*(x/Real.exp 1*Real.exp y) := by field_simp <;> ring
        _ ≤ (Real.exp g)*r*y := by rw [←ye]; gcongr
        _ = t*y := by rw [tdef]; ring
  cases n with
  | zero => exact mul_nonneg (mul_nonneg ez.le hr.le) yp
  | succ k =>
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (compare _ (tower_nonneg B rx k) (tv k) (bound k) k)) rx).trans_eq
    change r*x*Real.exp y = Real.exp 1*r*y
    calc
      _ = Real.exp 1*r*(x/Real.exp 1*Real.exp y) := by field_simp <;> ring
      _ = _ := by rw [←ye]

theorem rooted_domination (B : Weights) (R : 0 < radius B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    rooted B (radius B*x) ≤ Real.exp 1*radius B*rooted forest (x/Real.exp 1) := by
  apply root_le
  intro n
  apply at_radius R ((tower_cont B n).comp (continuous_id.mul continuous_const))
    ((continuous_const.mul continuous_id).mul continuous_const)
  intro r hr hrR
  obtain ⟨s,hs,lt⟩ := bigger B hrR
  exact finite_normalized B hr lt hs.2 hx n

end BlockForest
end

section
namespace BlockForest
open Filter Set MeasureTheory intervalIntegral
open scoped Topology

/-- Removing the pointing gives the coefficientwise integral of T(z)/z.
The value at zero is the single rooted vertex. -/
def density (B : Weights) (z : ℝ) := if z=0 then 1 else rooted B z / z

def connected (B : Weights) (z : ℝ) := ∫ u in 0..z, density B u

/-- Arbitrary graphs are the labelled SET of their connected components. -/
def allGraphs (B : Weights) (z : ℝ) := Real.exp (connected B z)

theorem density_mono (B : Weights) {a : ℝ} (ha : FiniteAt B a) :
    MonotoneOn (density B) (Icc 0 a) := by
  intro r hr s hs hrs
  by_cases es : s=0
  · have er := hr.1.antisymm' (hrs.trans_eq es)
    rw [er,es]
  have sp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm es)
  have fs := finite_down B hs.1 hs.2 ha
  by_cases er : r=0
  · rw [er,density,density,if_pos rfl,if_neg es]
    exact (one_le_div sp).mpr (root_lower B fs)
  have rp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm er)
  have fr := finite_down B hr.1 hrs fs
  have h := Real.exp_le_exp.mpr (root_activity_mono B rp hrs fs)
  simpa [density,er,es,rootLog,Real.exp_log (div_pos (rp.trans_le (root_lower B fr)) rp),
    Real.exp_log (div_pos (sp.trans_le (root_lower B fs)) sp)] using h

theorem density_scaled (B : Weights) {a : ℝ} (ha : 0 ≤ a) (h : FiniteAt B a) :
    IntervalIntegrable (fun x => density B (a*x)) volume 0 1 := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro t ht u hu htu
  apply density_mono B h (show a*t ∈ Icc 0 a from
    ⟨mul_nonneg ha ht.1,mul_le_of_le_one_right ha ht.2⟩)
    (show a*u ∈ Icc 0 a from ⟨mul_nonneg ha hu.1,mul_le_of_le_one_right ha hu.2⟩)
    (mul_le_mul_of_nonneg_left htu ha)

theorem connected_scaled (B : Weights) (a : ℝ) :
    connected B a = a * ∫ u in 0..1, density B (a*u) := by
  simpa [connected] using (smul_integral_comp_mul_left (density B) a (a:=0) (b:=1)).symm

theorem density_domination (B : Weights) (R : 0 < radius B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    density B (radius B*x) ≤ density forest (x/Real.exp 1) := by
  by_cases e : x=0
  · simp [e,density]
  have xp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm e)
  have ep := Real.exp_pos (1:ℝ)
  rw [density,density,if_neg (mul_pos R xp).ne',if_neg (div_pos xp ep).ne']
  apply (div_le_div_iff₀ (mul_pos R xp) (div_pos xp ep)).mpr
  have cmp := rooted_domination B R hx
  apply (mul_le_mul_of_nonneg_right cmp (div_nonneg xp.le ep.le)).trans_eq
  field_simp
  <;> ring

theorem connected_domination (B : Weights) (R : 0 < radius B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    connected B (radius B*x) ≤ Real.exp 1*radius B*connected forest (x/Real.exp 1) := by
  let e := Real.exp 1
  have ep : 0 < e := Real.exp_pos _
  have rx := mul_nonneg R.le hx.1
  have f1 := finite_down B rx (mul_le_of_le_one_right R.le hx.2) (radius_finite B R)
  have f2 := forest_finite (div_nonneg hx.1 ep.le) (div_le_div_of_nonneg_right hx.2 ep.le)
  have cmp : (∫ u in (0:ℝ)..1, density B (radius B*x*u)) ≤ ∫ u in (0:ℝ)..1, density forest (x/e*u) := by
    apply integral_mono_on zero_le_one (density_scaled B rx f1) (density_scaled forest (div_nonneg hx.1 ep.le) f2)
    intro u hu
    have xu : x*u ∈ Icc 0 1 := ⟨mul_nonneg hx.1 hu.1, mul_le_one₀ hx.2 hu.1 hu.2⟩
    simpa [e,mul_assoc,div_mul_eq_mul_div] using density_domination B R xu
  rw [connected_scaled B,connected_scaled forest]
  calc
    _ ≤ radius B*x*(∫ u in (0:ℝ)..1, density forest (x/e*u)) := mul_le_mul_of_nonneg_left cmp rx
    _ = _ := by dsimp [e]; field_simp

theorem all_domination (B : Weights) (R : 0 < radius B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    allGraphs B (radius B*x)-1 ≤ Real.exp 1*radius B*(allGraphs forest (x/Real.exp 1)-1) := by
  let t := Real.exp 1*radius B
  have ht : 0 ≤ t := mul_nonneg (Real.exp_pos _).le R.le
  have t1 : t ≤ 1 := by simpa [t,mul_comm] using (le_div_iff₀ (Real.exp_pos 1)).mp (radius_upper B)
  let c := connected forest (x/Real.exp 1)
  have chord := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ c) (sub_nonneg.mpr t1) ht (show (1-t)+t=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at chord
  have le := Real.exp_le_exp.mpr (connected_domination B R hx)
  change Real.exp (connected B (radius B*x))-1 ≤ t*(Real.exp c-1)
  change Real.exp (connected B (radius B*x)) ≤ Real.exp (t*c) at le
  linarith

end BlockForest
end

section
namespace BlockForest
open Filter Set MeasureTheory intervalIntegral
open scoped Topology

def branch (t : ℝ) := t * Real.exp (-t)

theorem branch_deriv (t : ℝ) : HasDerivAt branch ((1-t)*Real.exp (-t)) t := by
  have h := (hasDerivAt_id t).mul ((hasDerivAt_id t).neg.exp)
  convert h using 1
  · rfl
  · simp
    ring

theorem branch_strict : StrictMonoOn branch (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by unfold branch; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  rw [(branch_deriv x).deriv]
  exact mul_pos (sub_pos.mpr hx.2) (Real.exp_pos _)

theorem branch_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ branch t := mul_nonneg ht (Real.exp_pos _).le

theorem branch_supersol (t : ℝ) : branch t * Real.exp t = t := by
  simp [branch,mul_assoc,Real.exp_neg]

theorem forest_inverse {t : ℝ} (ht : t ∈ Icc 0 1) : rooted forest (branch t)=t := by
  have hz := branch_nonneg ht.1
  have bound := forest_supersol hz ht.1 (branch_supersol t).le
  have fin : FiniteAt forest (branch t) := ⟨t, by rintro _ ⟨n,rfl⟩; exact bound n⟩
  let w := rooted forest (branch t)
  have wp : 0 ≤ w := hz.trans (root_lower forest fin)
  have wt : w ≤ t := root_le _ bound
  apply branch_strict.injOn (show w ∈ Icc 0 1 from ⟨wp,wt.trans ht.2⟩) ht
  change w * Real.exp (-w) = branch t
  have eq : w = branch t * Real.exp w := forest_eq hz fin
  calc
    _ = (branch t*Real.exp w) * Real.exp (-w) := congrArg (· * Real.exp (-w)) eq
    _ = _ := by simp [mul_assoc,Real.exp_neg]

theorem forest_density_inverse {t : ℝ} (ht : t ∈ Icc 0 1) : density forest (branch t)=Real.exp t := by
  by_cases e : t=0
  · simp [e,branch,density]
  have hp := lt_of_le_of_ne ht.1 (Ne.symm e)
  have bn : branch t ≠ 0 := (mul_pos hp (Real.exp_pos (-t))).ne'
  rw [density,if_neg bn,forest_inverse ht,branch,Real.exp_neg]
  field_simp

theorem forest_connected : connected forest (1/Real.exp 1)=1/2 := by
  let d := fun t : ℝ => (1-t)*Real.exp (-t)
  have sub := integral_comp_mul_deriv_of_deriv_nonneg (a:=0) (b:=1) (f:=branch) (f':=d) (g:=density forest)
    (by unfold branch; fun_prop) (fun t _ => branch_deriv t) (by
      intro t ht
      simp only [min_eq_left zero_le_one,max_eq_right zero_le_one] at ht
      exact mul_nonneg (sub_nonneg.mpr ht.2.le) (Real.exp_pos _).le)
  have direct : (∫ t in (0:ℝ)..1,(density forest ∘ branch) t*d t) = ∫ t in (0:ℝ)..1,(1-t) := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp [Function.comp_apply,forest_density_inverse ht,d,Real.exp_neg,←mul_assoc,mul_comm (Real.exp t)]
  have left : branch 0=0 := by simp [branch]
  have right : branch 1=1/Real.exp 1 := by simp [branch,Real.exp_neg,one_div]
  rw [left,right] at sub
  rw [connected,←sub,direct]
  have a : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  have b : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable ..
  rw [intervalIntegral.integral_sub a b]
  simp [integral_id]
  <;> norm_num

theorem endpoint_exp (B : Weights) (R : 0 < radius B) :
    allGraphs B (radius B) ≤ Real.exp (Real.exp 1*radius B/2) := by
  have h := connected_domination B R (x:=1) (by simp)
  rw [mul_one,forest_connected] at h
  apply Real.exp_le_exp.mpr
  linarith

theorem endpoint_linear (B : Weights) (R : 0 < radius B) :
    allGraphs B (radius B) ≤ 1+Real.exp 1*(Real.exp (1/2)-1)*radius B := by
  have h := all_domination B R (x:=1) (by simp)
  rw [mul_one] at h
  change _ - 1 ≤ _ * (Real.exp (connected forest (1/Real.exp 1)) - 1) at h
  rw [forest_connected] at h
  linarith

theorem coefficient_lt_two : Real.exp 1*(Real.exp (1/2)-1)<2 := by
  have e : Real.exp 1 < 11/4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have s : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by rw [←Real.exp_add]; norm_num
  have bound : Real.exp (1/2) < 5/3 := by nlinarith [sq_nonneg (Real.exp (1/2)-5/3),Real.exp_pos (1/2)]
  have prod := mul_lt_mul_of_pos_left (sub_lt_sub_right bound 1) (Real.exp_pos 1)
  nlinarith

theorem forest_attains : allGraphs forest (radius forest) =
    1+Real.exp 1*(Real.exp (1/2)-1)*radius forest := by
  rw [forest_radius,allGraphs,forest_connected]
  field_simp
  <;> ring

end BlockForest
end

section
namespace BlockForest
open Set Filter MeasureTheory intervalIntegral
open scoped ENNReal Topology

/-- The finite-height sample consists of an unordered labelled collection of
unrooted connected block trees. Each component is counted with weight
1/|V| to forget the distinguished vertex, in addition to its local SET
symmetries. The limit admits components of arbitrary finite height. -/
def graphLevel (L : Library) (n : ℕ) := unordered (unpoint (assemblies L n))

def graphEGF (L : Library) (z : ℝ) := ⨆ n, mass (graphLevel L n) (ENNReal.ofReal z)

theorem level_positive (L : Library) (h : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ levelIntegral L h z := by
  apply integral_nonneg hz
  intro u hu
  exact div_nonneg (tower_nonneg _ hu.1 h) hu.1

theorem tower_integrable (B : Weights) (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => tower B u m / u) volume a b := by
  cases m with
  | zero => simpa [tower] using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume a b)
  | succ m =>
    have base : IntervalIntegrable (fun u => Real.exp (polynomial B m (tower B u m))) volume a b :=
      (Real.continuous_exp.comp ((poly_cont B m).comp (tower_cont B m))).intervalIntegrable ..
    apply base.congr_uIoo
    intro u hu
    rw [uIoo_of_le hab] at hu
    change Real.exp _ = u * Real.exp _ / u
    field_simp [(ha.trans_lt hu.1).ne']

theorem level_mono (L : Library) {z : ℝ} (hz : 0 ≤ z) {h k : ℕ} (le : h ≤ k) :
    levelIntegral L h z ≤ levelIntegral L k z := by
  apply integral_mono_on hz (tower_integrable _ h le_rfl hz) (tower_integrable _ k le_rfl hz)
  intro u hu
  exact div_le_div_of_nonneg_right (tower_depth _ hu.1 le) hu.1

theorem level_limit (L : Library) {z : ℝ} (hz : 0 < z) (fin : FiniteAt (weights L) z) :
    Tendsto (fun h => levelIntegral L h z) atTop (𝓝 (connected (weights L) z)) := by
  let B := weights L
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => density B z)
  · exact .of_forall fun n => ((tower_cont B n).measurable.div measurable_id).aestronglyMeasurable
  · exact .of_forall fun n => .of_forall fun u hu => by
      rw [uIoc_of_le hz.le] at hu
      have f := finite_down B hu.1.le hu.2 fin
      have adm := density_mono B fin (show u ∈ Icc 0 z from ⟨hu.1.le,hu.2⟩) (right_mem_Icc.mpr hz.le) hu.2
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (tower_nonneg B hu.1.le _) hu.1.le)]
      apply (div_le_div_of_nonneg_right (tower_le B f n) hu.1.le).trans
      simpa [density,hu.1.ne'] using adm
  · exact intervalIntegrable_const
  · exact .of_forall fun u hu => by
      rw [uIoc_of_le hz.le] at hu
      have f := finite_down B hu.1.le hu.2 fin
      simpa [density,hu.1.ne'] using (tower_tendsto B hu.1.le f).div_const u

theorem graph_mass (L : Library) {z : ℝ} (hz : 0 < z) (fin : FiniteAt (weights L) z) :
    graphEGF L z = ENNReal.ofReal (allGraphs (weights L) z) := by
  let f (n : ℕ) := mass (graphLevel L n) (ENNReal.ofReal z)
  have eval (n : ℕ) : f n = ENNReal.ofReal (Real.exp (levelIntegral L n z)) :=
    mass_unordered _ _ (level_positive L n hz.le) (unpoint_mass L n hz)
  have mono : Monotone f := by
    intro i j ij
    rw [eval,eval]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (level_mono L hz.le ij))
  have lim : Tendsto f atTop (𝓝 (ENNReal.ofReal (allGraphs (weights L) z))) := by
    rw [funext eval]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp (level_limit L hz fin))
  exact tendsto_nhds_unique (tendsto_atTop_iSup mono) lim

end BlockForest
end

section
namespace BlockForest
open Set Filter MeasureTheory intervalIntegral
open scoped ENNReal Topology

def graphRadius (L : Library) := sSup {z : ℝ | 0 ≤ z ∧ graphEGF L z ≠ ∞}

theorem egf_zero (L : Library) : graphEGF L 0 = 1 := by
  have eq (n : ℕ) : mass (unpoint (assemblies L n)) 0=0 := by
    rw [mass_coeff,tsum_eq_single 0 (fun k hk => by simp [zero_pow hk]),unpoint_zero,zero_mul]
  unfold graphEGF
  simp only [ENNReal.ofReal_zero]
  have single (n : ℕ) : mass (graphLevel L n) 0=1 := by
    simpa [graphLevel] using mass_unordered _ 0 (v:=0) le_rfl (by simpa using eq n)
  simp [single]

theorem level_lower (L : Library) {r z : ℝ} (hr : 0 ≤ r) (lt : r < z) (n : ℕ) :
    (z-r)*(tower (weights L) r n/z) ≤ levelIntegral L n z := by
  let B := weights L
  have zp := hr.trans_lt lt
  have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 z)] fun u => tower B u n/u := by
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro u hu
    exact div_nonneg (tower_nonneg _ hu.1.le _) hu.1.le
  calc
    _ = ∫ _ in r..z, tower B r n/z := by simp [B, mul_comm]; ring
    _ ≤ ∫ u in r..z,tower B u n/u := by
      apply integral_mono_on lt.le intervalIntegrable_const (tower_integrable _ n hr lt.le)
      intro u hu
      by_cases e : u=0
      · have rz : r=0 := hr.antisymm' (hu.1.trans_eq e)
        cases n <;> simp [rz,e,tower]
      have up : 0 < u := (hr.trans hu.1).lt_of_ne (Ne.symm e)
      exact (div_le_div_of_nonneg_right (tower_mono B hr hu.1 n) zp.le).trans
        (div_le_div_of_nonneg_left (tower_nonneg _ up.le n) up hu.2)
    _ ≤ _ := integral_mono_interval hr lt.le le_rfl nn (tower_integrable _ n le_rfl zp.le)

theorem interior_finite (L : Library) {r z : ℝ} (hr : 0 ≤ r) (lt : r < z) (h : graphEGF L z ≠ ∞) :
    FiniteAt (weights L) r := by
  let M := (graphEGF L z).toReal
  have zp := hr.trans_lt lt
  refine ⟨M*z/(z-r),?_⟩
  rintro _ ⟨n,rfl⟩
  have H := mass_unordered _ _ (level_positive L n zp.le) (unpoint_mass L n zp)
  have U : mass (graphLevel L n) (ENNReal.ofReal z) ≤ graphEGF L z := le_iSup (fun j => mass (graphLevel L j) (ENNReal.ofReal z)) n
  rw [show mass (graphLevel L n) (ENNReal.ofReal z)=_ from H] at U
  have upper : Real.exp (levelIntegral L n z) ≤ M := by
    simpa only [M, ENNReal.toReal_ofReal (Real.exp_pos _).le] using (ENNReal.toReal_mono h U)
  have lin : levelIntegral L n z ≤ M := by linarith [Real.add_one_le_exp (levelIntegral L n z)]
  have low := (level_lower L hr lt n).trans lin
  rw [le_div_iff₀ (sub_pos.mpr lt)]
  have c := mul_le_mul_of_nonneg_right low zp.le
  field_simp at c
  linarith

/-- The radius used in the bound is the actual partition-function radius
of the unrestricted graph assemblies. -/
theorem radius_eq (L : Library) (R : 0 < radius (weights L)) :
    graphRadius L=radius (weights L) := by
  let B := weights L
  let A := {z : ℝ | 0 ≤ z ∧ graphEGF L z ≠ ∞}
  have up (s : ℝ) (hs : s∈A) : s ≤ radius B := by
    by_contra! bad
    obtain ⟨r,hr,lt⟩ := exists_between bad
    have rf := interior_finite L (R.trans hr).le lt hs.2
    exact hr.not_ge (le_csSup (bdd_region B) ⟨(R.trans hr).le,rf⟩)
  have mem : radius B∈A := by
    refine ⟨R.le,?_⟩
    rw [graph_mass L R (radius_finite B R)]
    exact ENNReal.ofReal_ne_top
  exact (csSup_le ⟨_,mem⟩ up).antisymm (le_csSup ⟨radius B,fun s hs => up s hs⟩ mem)

end BlockForest
end

section
namespace BlockForest
open Set Filter
open scoped ENNReal Topology

theorem edge_dominates (B : Weights) {z : ℝ} (hz : 0≤z) (n : ℕ) : tower forest z n ≤ tower B z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply mul_le_mul_of_nonneg_left _ hz
    apply Real.exp_le_exp.mpr
    change polynomial forest n (tower forest z n) ≤ polynomial B n (tower B z n)
    cases n with
    | zero => simp [polynomial]
    | succ n =>
      rw [forest_polynomial]
      apply ih.trans
      calc
        _ = polynomial B 1 (tower B z (n+1)) := by simp [polynomial,B.edge]
        _ ≤ _ := poly_depth B (by omega) (tower_nonneg B hz _)

theorem root_radius_bound (B : Weights) (R : 0 < radius B) : rooted B (radius B) ≤ 1 := by
  apply root_le
  intro n
  apply at_radius R (tower_cont B n) continuous_const
  intro r hr hR
  obtain ⟨s,hs,hrs⟩ := bigger B hR
  have fr := finite_down B hr.le hrs.le hs.2
  exact (tower_le B fr n).trans ((root_le_log B hr fr).trans (log_lt_one B hr hrs hs.2).le)

theorem extra_strict (B : Weights) (R : 0 < radius B) {k : ℕ} (hk : 0 < k) (ha : 0 < B.a k) :
    radius B < 1/Real.exp 1 := by
  by_contra! h
  have eq := (radius_upper B).antisymm h
  have atR := radius_finite B R
  have ez := Real.exp_pos (1:ℝ)
  have F : rooted forest (radius B)=1 := by
    rw [eq]
    have := forest_inverse (t:=1) (by simp)
    simpa [branch,Real.exp_neg,one_div] using this
  have hleft : rooted forest (radius B) ≤ rooted B (radius B) :=
    root_le _ fun n => (edge_dominates B R.le n).trans (tower_le _ atR n)
  have e : rooted B (radius B)=1 := (root_radius_bound B R).antisymm (F ▸ hleft)
  have one : rootLog B (radius B)=1 := by rw [rootLog, e, eq]; simp
  have p := poly_le_log B R atR (k+1)
  rw [e,one] at p
  have z : polynomial B 1 1=1 := by simp [polynomial,B.edge]
  have coeff := poly_depth B (n:=1) (m:=k) (by omega) (t:=1) zero_le_one
  rw [z] at coeff
  rw [polynomial,Finset.sum_range_succ] at p
  change 1 ≤ ∑ j ∈ Finset.range k,_ at coeff
  simp only [one_pow,mul_one] at p coeff
  linarith

theorem sharp_weights (B : Weights) (R : 0 < radius B) :
    allGraphs B (radius B) = 1+Real.exp 1*(Real.exp (1/2)-1)*radius B ↔ B.a = forest.a := by
  constructor
  · intro eq
    funext k
    cases k with
    | zero => simp [B.edge,forest]
    | succ k =>
      simp [forest]
      by_contra! nz
      have p := (B.nonneg _).lt_of_ne (Ne.symm nz)
      have small := extra_strict B R (Nat.succ_pos k) p
      let t := Real.exp 1*radius B
      have ha : 0<t := mul_pos (Real.exp_pos _) R
      have hb : t<1 := by simpa [t,mul_comm] using (lt_div_iff₀ (Real.exp_pos 1)).mp small
      have chord := strictConvexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1/2:ℝ)) (by norm_num)
        (sub_pos.mpr hb) ha (show (1-t)+t=1 by ring)
      simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at chord
      have ex := endpoint_exp B R
      change allGraphs B (radius B) ≤ Real.exp (t/2) at ex
      have ident : t*(1/2:ℝ)=t/2 := by ring
      rw [ident] at chord
      have pe : allGraphs B (radius B)<1+t*(Real.exp (1/2)-1) := by linarith
      rw [eq] at pe
      dsimp [t] at pe
      linarith
  · intro eq
    have e : B=forest := by
      have extWeights (A D : Weights) (h : A.a = D.a) : A = D := by
        cases A; cases D; congr
      exact extWeights _ _ eq
    rw [e]
    exact forest_attains

theorem graph_radius_le (L : Library) : graphRadius L ≤ radius (weights L) := by
  have zr : 0 ≤ radius (weights L) := le_csSup (bdd_region _) ⟨le_rfl,finite_zero _⟩
  unfold graphRadius
  apply csSup_le (s := {z : ℝ | 0 ≤ z ∧ graphEGF L z ≠ ∞}) ⟨0,le_rfl,by rw [egf_zero]; simp⟩
  intro s hs
  by_contra! bad
  obtain ⟨r,hr,lt⟩ := exists_between bad
  have rf := interior_finite L (zr.trans hr.le) lt hs.2
  exact hr.not_ge (le_csSup (bdd_region _) ⟨zr.trans hr.le,rf⟩)

/-- All three numeric inequalities at the actual EGF radius, with the
sharp coefficient attained exactly by edge-only block libraries. -/
theorem graph_extremal (L : Library) (positive : 0 < graphRadius L) :
    let r := graphRadius L
    let G := (graphEGF L r).toReal
    r ≤ 1/Real.exp 1 ∧ G ≤ Real.exp (Real.exp 1*r/2) ∧
    G ≤ 1+Real.exp 1*(Real.exp (1/2)-1)*r ∧ 1+Real.exp 1*(Real.exp (1/2)-1)*r < 1+2*r ∧
    (G = 1+Real.exp 1*(Real.exp (1/2)-1)*r ↔ ∀ k, L.shapes (k+1)=∅) := by
  dsimp only
  have R := positive.trans_le (graph_radius_le L)
  rw [radius_eq L R,graph_mass L R (radius_finite _ R),ENNReal.toReal_ofReal (show 0 ≤ allGraphs _ _ from (Real.exp_pos _).le)]
  refine ⟨radius_upper _,endpoint_exp _ R,endpoint_linear _ R,
    add_lt_add_right (mul_lt_mul_of_pos_right coefficient_lt_two R) 1,?_⟩
  rw [sharp_weights _ R]
  constructor
  · intro eq k
    have h := congrFun eq (k+1)
    have dh : ((k+1+1).factorial:ℝ)≠0 := by positivity
    simpa [weights,forest,div_eq_zero_iff,dh] using h
  · intro h
    funext k
    cases k with
    | zero => exact (weights L).edge
    | succ k => simp [weights,forest,h]

/-- Pointwise dominance of the entire freely generated partition function
by the forest after radius normalization. -/
theorem graph_domination (L : Library) (positive : 0 < graphRadius L) {x : ℝ} (hx : x∈Icc 0 1) :
    (graphEGF L (graphRadius L*x)).toReal-1 ≤
      Real.exp 1*graphRadius L*(allGraphs forest (x/Real.exp 1)-1) := by
  have R := positive.trans_le (graph_radius_le L)
  rw [radius_eq L R]
  by_cases e : x=0
  · simp [e,egf_zero,allGraphs,connected]
  have p := lt_of_le_of_ne hx.1 (Ne.symm e)
  have h := finite_down _ (mul_nonneg R.le hx.1) (mul_le_of_le_one_right R.le hx.2) (radius_finite _ R)
  rw [graph_mass L (mul_pos R p) h,ENNReal.toReal_ofReal (show 0 ≤ allGraphs _ _ from (Real.exp_pos _).le)]
  exact all_domination _ R hx

end BlockForest
end

section
namespace BlockForest
open Finset

/-- Evaluate an ordered tuple at its named port. -/
def port (A : Family) : (m : ℕ) → (sequence A m).Outcome → Fin m → A.Outcome
  | 0,_,i => Fin.elim0 i
  | n+1,x,i => Fin.cases x.1 (port A n x.2) i

theorem sequence_order (A : Family) (n : ℕ) (x : (sequence A n).Outcome) :
    (sequence A n).order x = ∑ j,A.order (port A n x j) := by
  induction n with
  | zero => simp [sequence,unitFamily]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change A.order x.1 + (sequence A n).order x.2 =
      A.order x.1 + ∑ j, A.order (port A n x.2 j)
    exact congrArg (A.order x.1 + ·) (ih x.2)

structure FiniteGraph where
  V : Type
  finite : Fintype V
  graph : SimpleGraph V

attribute [instance] FiniteGraph.finite

structure RootedGraph extends FiniteGraph where
  root : V

abbrev Interior {m : ℕ} {a : Fin m→ℕ} (C : (i : Fin m) → Fin (a i) → RootedGraph) :=
  (i : Fin m) × (j : Fin (a i)) × (C i j).V

/-- Distinct child interiors share no vertices. The root port in every
incident block is one common graph vertex. The remaining ports are
identified with the distinguished vertices of the corresponding children. -/
def embedBlock {m : ℕ} {a : Fin m→ℕ} (C : (i : Fin m) → Fin (a i) → RootedGraph) (i : Fin m) :
    Fin (a i+1) ↪ Option (Interior C) :=
  (finSuccEquiv (a i)).toEmbedding.trans ((⟨fun j => (⟨i,j,(C i j).root⟩ : Interior C), by
    intro j k eq
    change Sigma.mk i _ = Sigma.mk i _ at eq
    have := (Sigma.mk.inj_iff.mp eq).2
    exact Sigma.mk.inj_iff.mp (eq_of_heq this) |>.1⟩ : Fin (a i) ↪ Interior C).optionMap)

def embedChild {m : ℕ} {a : Fin m→ℕ} (C : (i : Fin m) → Fin (a i) → RootedGraph)
    (i : Fin m) (j : Fin (a i)) : (C i j).V ↪ Option (Interior C) where
  toFun x := some ⟨i,j,x⟩
  inj' x y h := by simpa using h

def realizeNode {m : ℕ} {a : Fin m→ℕ} (H : (i : Fin m) → SimpleGraph (Fin (a i+1)))
    (C : (i : Fin m) → Fin (a i) → RootedGraph) : RootedGraph where
  V := Option (Interior C)
  finite := inferInstance
  root := none
  graph := (⨆ i,(H i).map (embedBlock C i)) ⊔ (⨆ (i : Fin m) (j : Fin (a i)),(C i j).graph.map (embedChild C i j))

theorem card_node {m : ℕ} {a : Fin m→ℕ} (H : (i : Fin m) → SimpleGraph (Fin (a i+1)))
    (C : (i : Fin m) → Fin (a i) → RootedGraph) :
    Fintype.card (realizeNode H C).V = 1 + ∑ i,∑ j,Fintype.card (C i j).V := by
  change Fintype.card (Option ((i : Fin m) × (j : Fin (a i)) × (C i j).V))=_
  simp [Fintype.card_sigma,add_comm]

def realizeRoot (L : Library) : (n : ℕ) → (assemblies L n).Outcome → RootedGraph
  | 0,c => Empty.elim c
  | n+1,c =>
    let A := assemblies L n
    let b := port (incident L n A) c.2.1 c.2.2
    realizeNode (a:=fun i => (b i).1.val+1) (fun i => (b i).2.1.val)
      (fun i j => realizeRoot L n (port A _ (b i).2.2 j))

theorem card_realize (L : Library) (n : ℕ) (c : (assemblies L n).Outcome) :
    Fintype.card (realizeRoot L n c).V = (assemblies L n).order c := by
  induction n with
  | zero => exact Empty.elim c
  | succ n ih =>
    let A := assemblies L n
    let b := port (incident L n A) c.2.1 c.2.2
    rw [realizeRoot,card_node]
    change 1 + ∑ i,∑ j,Fintype.card (realizeRoot L n (port A _ (b i).2.2 j)).V =
      1 + (sequence (incident L n A) c.2.1).order c.2.2
    apply congrArg (1 + ·)
    refine Eq.trans ?_ (sequence_order (incident L n A) c.2.1 c.2.2).symm
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [ih]
    exact (sequence_order A _ (b i).2.2).symm

/-- The unrestricted sample is the disjoint union of its graph components.
The exponent of z in its weight counts the vertices of this simple graph. -/
def realizeGraph (L : Library) (n : ℕ) (c : (graphLevel L n).Outcome) : FiniteGraph := by
  let R (j : Fin c.1) := realizeRoot L n (port (unpoint (assemblies L n)) c.1 c.2 j)
  let V := (j : Fin c.1) × (R j).V
  let embed (j : Fin c.1) : (R j).V ↪ V := ⟨fun x => (⟨j,x⟩ : (i : Fin c.1) × (R i).V),fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  exact ⟨V,inferInstance,⨆ j,(R j).graph.map (embed j)⟩

theorem graph_order (L : Library) (n : ℕ) (c : (graphLevel L n).Outcome) :
    Fintype.card (realizeGraph L n c).V = (graphLevel L n).order c := by
  change Fintype.card ((j : Fin c.1) × (realizeRoot L n (port (unpoint (assemblies L n)) c.1 c.2 j)).V) =
    (sequence (unpoint (assemblies L n)) c.1).order c.2
  rw [Fintype.card_sigma]
  refine Eq.trans ?_ (sequence_order (unpoint (assemblies L n)) c.1 c.2).symm
  apply Finset.sum_congr rfl
  intro j _
  exact card_realize L n _

end BlockForest
end

section
namespace BlockForest
open Set
open scoped ENNReal

/-- The edge-only library. Its unrestricted assemblies are forests. -/
def treeShapes : (k : ℕ) → Finset (SimpleGraph (Fin (k+2)))
  | 0 => {⊤}
  | _+1 => ∅

theorem edges_connected (k : ℕ) (G : SimpleGraph (Fin (k+2))) (h : G∈treeShapes k) :
    G.Connected ∧ ∀ v : Fin (k+2), (G.induce {v}ᶜ).Connected := by
  cases k with
  | succ k => simpa [treeShapes] using h
  | zero =>
    have e : G=⊤ := by simpa [treeShapes] using h
    subst G
    refine ⟨SimpleGraph.connected_top,?_⟩
    intro v
    have ne : Nonempty ↥({v}ᶜ : Set (Fin 2)) := by
      by_cases e : v=0
      · exact ⟨1, by simp [e]⟩
      · exact ⟨0,by simp [Ne.symm e]⟩
    change ((SimpleGraph.completeGraph (Fin 2)).induce _).Connected
    rw [SimpleGraph.induce_top]
    exact SimpleGraph.connected_top

theorem edges_invariant (k : ℕ) (G : SimpleGraph (Fin (k+2))) (h : G∈treeShapes k)
    (H : SimpleGraph (Fin (k+2))) (iso : Nonempty (G ≃g H)) : H∈treeShapes k := by
  cases k with
  | succ _ => simpa [treeShapes] using h
  | zero =>
    have e : G=⊤ := by simpa [treeShapes] using h
    subst G
    obtain ⟨f⟩ := iso
    apply Finset.mem_singleton.mpr
    ext a b
    obtain ⟨u,rfl⟩ := f.surjective a
    obtain ⟨v,rfl⟩ := f.surjective b
    simp [f.map_adj_iff]

def onlyEdges : Library where
  shapes := treeShapes
  edge := rfl
  blocks := edges_connected
  invariant := edges_invariant

theorem weights_edges : weights onlyEdges=forest := by
  have e : (weights onlyEdges).a=forest.a := by
    funext n
    cases n with
    | zero => exact (weights onlyEdges).edge
    | succ n => simp [weights,onlyEdges,treeShapes,forest]
  cases eq : weights onlyEdges with
  | mk a ha he => simpa [eq,forest] using e

theorem graph_forest_attains : graphRadius onlyEdges=1/Real.exp 1 ∧
    (graphEGF onlyEdges (graphRadius onlyEdges)).toReal =
      1+Real.exp 1*(Real.exp (1/2)-1)*graphRadius onlyEdges := by
  have R : 0<radius (weights onlyEdges) := by rw [weights_edges,forest_radius]; positivity
  rw [radius_eq _ R,graph_mass _ R (radius_finite _ R),weights_edges,ENNReal.toReal_ofReal (show 0 ≤ allGraphs _ _ from (Real.exp_pos _).le)]
  exact ⟨forest_radius,forest_attains⟩

end BlockForest
end
