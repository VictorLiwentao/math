module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace OnePointGap
open Finset Filter Topology Real

def width (n : ℕ) : ℕ := 2^(n+1)
def prob (n : ℕ) : ℝ := (width n : ℝ)⁻¹
abbrev Sites := (n : ℕ) × Fin ((width n)^4)
abbrev Point := Option Sites
def p : Point → ℝ
  | none => 0
  | some a => prob a.1

def rad (c s : ℝ) := s+c*s^2
def diag (c t s : ℝ) := exp (2*t*rad c s)-exp (2*t*s^2)
def gram (c t : ℝ) (i j : Point) :=
  exp (2*t*p i*p j) + if i=j then diag c t (p i) else 0
def scaledDist (c : ℝ) (i j : Point) := if i=j then 0 else rad c (p i)+rad c (p j)-2*p i*p j

theorem width_pos (n : ℕ) : 0<width n := by unfold width; positivity
theorem width_succ (n : ℕ) : width (n+1)=2*width n := by unfold width; rw [pow_succ,mul_comm]
theorem prob_pos (n : ℕ) : 0<prob n := inv_pos.mpr (by exact_mod_cast width_pos n)
theorem prob_le (n : ℕ) : prob n≤1/2 := by
  unfold prob width
  rw [inv_eq_one_div]; apply one_div_le_one_div_of_le (by norm_num)
  norm_cast; exact (show 2≤2^(n+1) by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by decide) n))
theorem prob_succ (n : ℕ) : prob (n+1)=prob n/2 := by
  simp [prob,width_succ,mul_comm,div_eq_mul_inv]
theorem prob_form (n : ℕ) : prob n=(1/2:ℝ)^(n+1) := by simp [prob,width,one_div]
theorem prob_limit : Tendsto prob atTop (𝓝 0) := by
  change Tendsto (fun n => prob n) atTop (𝓝 0)
  simpa only [Function.comp_def,prob_form] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
theorem p_bounds (i : Point) : 0≤p i ∧ p i≤1/2 := by
  cases i with
  | none => norm_num [p]
  | some a => exact ⟨(prob_pos _).le,prob_le _⟩
theorem diag_bound {c t s : ℝ} (hc : 0≤c) (ht : 0≤t) (hs : 0≤s) (he : s≤1/2) :
    t*s ≤ diag c t s := by
  have h : t*s ≤ 2*t*(rad c s-s^2) := by
    unfold rad
    nlinarith [mul_nonneg (mul_nonneg ht hs) (show 0≤1-2*s by linarith),mul_nonneg (mul_nonneg ht hc) (sq_nonneg s)]
  have e := Real.add_one_le_exp (2*t*(rad c s-s^2))
  have ex : 1≤exp (2*t*s^2) := Real.one_le_exp (by positivity)
  calc
    t*s ≤ exp (2*t*(rad c s-s^2))-1 := by linarith
    _ ≤ (exp (2*t*(rad c s-s^2))-1)*exp (2*t*s^2) := le_mul_of_one_le_right (by linarith [mul_nonneg ht hs]) ex
    _ = _ := by rw [sub_mul,←Real.exp_add]; unfold diag; congr 2 <;> ring

theorem conjugacy (c t : ℝ) (i j : Point) :
    exp (-(t*scaledDist c i j))=exp (-(t*rad c (p i)))*exp (-(t*rad c (p j)))*gram c t i j := by
  by_cases h : i=j
  · subst j; simp [scaledDist,gram,diag,←Real.exp_add,show 2*t*p i*p i=2*t*(p i)^2 by ring]
    ring_nf
    simp [←Real.exp_add]
  · simp [scaledDist,gram,h,←Real.exp_add]; congr 1; ring

variable {I : Type*}
def moment (F : Finset I) (a x : I→ℝ) (k : ℕ) := ∑ i∈F, a i*(x i)^k
def form (F : Finset I) (a : I→ℝ) (K : I→I→ℝ) :=
  ∑ i∈F, ∑ j∈F,a i*a j*K i j

theorem exp_series (v : ℝ) : HasSum (fun k : ℕ => v^k/k.factorial) (exp v) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp v
theorem quadratic_series (t : ℝ) (F : Finset I) (a x : I→ℝ) :
    HasSum (fun k : ℕ => ((2*t)^k / k.factorial)*(moment F a x k)^2)
      (form F a (fun i j => exp (2*t*x i*x j))) := by
  let term (k : ℕ) (i j : I) := a i*a j*((2*t*x i*x j)^k/k.factorial)
  have hs (i j : I) : HasSum (fun k => term k i j) (a i*a j*exp (2*t*x i*x j)) :=
    (exp_series _).mul_left _
  have all := hasSum_sum (s:=F) (fun i _ => hasSum_sum (s:=F) (fun j _ => hs i j))
  apply all.congr_fun
  intro k
  simp only [term,moment,pow_two,Finset.sum_mul,Finset.mul_sum,mul_pow]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem quadratic_lower {t : ℝ} (ht : 0≤t) (F : Finset I) (a x : I→ℝ) :
    (moment F a x 0)^2+2*t*(moment F a x 1)^2+2*t^2*(moment F a x 2)^2 ≤
      form F a (fun i j => exp (2*t*x i*x j)) := by
  have H := quadratic_series t F a x
  have C := H.summable.sum_le_tsum (Finset.range 3) (fun _ _ => by positivity)
  rw [H.tsum_eq] at C
  norm_num [Finset.sum_range_succ,Nat.factorial] at C
  linarith only [C]

theorem gram_form (c t : ℝ) (F : Finset Point) (a : Point→ℝ) :
    form F a (gram c t)=form F a (fun i j => exp (2*t*p i*p j))+
      ∑ i∈F,diag c t (p i)*(a i)^2 := by
  classical
  simp only [form,gram,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  congr 1
  apply Finset.sum_congr rfl; intro i hi
  simp [Finset.sum_ite_eq,hi]; ring

theorem exp_tail {z : ℝ} (hz : 0≤z) (k : ℕ) :
    0≤exp z-∑ j∈range k,z^j/j.factorial ∧ exp z-∑ j∈range k,z^j/j.factorial≤z^k*exp z := by
  have H := exp_series z
  have tail := (summable_nat_add_iff k).mpr H.summable
  have eq := H.summable.sum_add_tsum_nat_add k
  rw [H.tsum_eq] at eq
  have T : exp z-∑ j∈range k,z^j/j.factorial=∑' j : ℕ,z^(j+k)/(j+k).factorial := by linarith
  rw [T]
  refine ⟨tsum_nonneg (fun i => by positivity),?_⟩
  rw [←H.tsum_eq,←tsum_mul_left]
  apply Summable.tsum_le_tsum _ tail (H.summable.mul_left _)
  intro j; rw [pow_add,mul_div_assoc',mul_comm (z^j)]
  exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hz _) (pow_nonneg hz _)) (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right ..))

end OnePointGap

namespace OnePointGap
open Finset Real Filter Topology

theorem prob_series : HasSum prob 1 := by
  have h := summable_geometric_two.hasSum.mul_right (1/2:ℝ)
  rw [tsum_geometric_two] at h
  norm_num at h
  exact h.congr_fun (fun i => by rw [prob_form,pow_succ])

theorem finite_mass (F : Finset Point) : ∑ i∈F,(p i)^5 ≤ 1 := by
  let f (i : Sites) := (prob i.1)^5
  have h (n : ℕ) : ∑' k : Fin ((width n)^4), f ⟨n,k⟩ = prob n := by
    simp [f,tsum_fintype,prob]
    field_simp [show (width n:ℝ)≠0 by exact_mod_cast (width_pos n).ne']
  have hf (n : ℕ) : Summable (fun k : Fin ((width n)^4) => f ⟨n,k⟩) := (hasSum_fintype _).summable
  have H : Summable f := (summable_sigma_of_nonneg (f:=f) (fun i => pow_nonneg (prob_pos _).le 5)).2
    ⟨hf,by simpa only [h] using prob_series.summable⟩
  have T := H.sum_le_tsum F.eraseNone (fun i _ => pow_nonneg (prob_pos _).le 5)
  rw [H.tsum_sigma' hf] at T
  simp_rw [h] at T
  rw [prob_series.tsum_eq, sum_eraseNone] at T
  convert T using 1
  apply Finset.sum_congr rfl; intro i _; cases i <;> simp [p,Option.elim',f]

def coeff (c t : ℝ) := t*(1+c)^3*exp (t*(1+c))+c+c^2
def residual (c t s : ℝ) := exp (t*rad c s)-1-t*s-(t*c+t^2/2)*s^2

theorem residual_bounds {c t s : ℝ} (hc : 0≤c) (ht : 0≤t) (hs : 0≤s) (hs' : s≤1) :
    0≤residual c t s ∧ residual c t s ≤ t^2*s^3*coeff c t := by
  let z := t*rad c s
  have hz : 0≤z := by dsimp [z,rad]; positivity
  have tail := exp_tail hz 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at tail
  have eq : residual c t s = (exp z-(1+z+z^2/2))+t^2*s^3*(c+c^2*s/2) := by
    unfold residual z rad; ring
  rw [eq]
  have radle : rad c s ≤ s*(1+c) := by
    unfold rad; nlinarith [mul_nonneg (mul_nonneg hc hs) (sub_nonneg.mpr hs')]
  have zle : z≤t*s*(1+c) := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left radle ht]
  have zle' : z≤t*(1+c) := by nlinarith [mul_nonneg (mul_nonneg ht (show 0≤1+c by linarith)) (sub_nonneg.mpr hs')]
  have bd := mul_le_mul (pow_le_pow_left₀ hz zle 3) (Real.exp_le_exp.mpr zle') (Real.exp_pos _).le (by positivity)
  have b2 : c+c^2*s/2 ≤ c+c^2 := by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hs'),sq_nonneg c]
  constructor
  · linarith [show 0≤t^2*s^3*(c+c^2*s/2) by positivity, tail.1]
  · unfold coeff; nlinarith only [tail.2,bd,mul_le_mul_of_nonneg_left b2 (show 0≤t^2*s^3 by positivity)]

def upper (c t : ℝ) := 1+t/2+(c+t/2)^2/2+t^3*(coeff c t)^2

theorem signed_upper {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (F : Finset Point) (b : Point→ℝ) (l : ℝ) :
    2*l*(∑ i∈F,b i*exp (t*rad c (p i))) ≤ form F b (gram c t) + l^2*upper c t := by
  let M := moment F b p
  have res (i : Point) :
      2*l*b i*residual c t (p i) ≤ diag c t (p i)*(b i)^2 + l^2*t^3*(coeff c t)^2*(p i)^5 := by
    obtain ⟨hs,hs'⟩ := p_bounds i
    obtain ⟨r,r'⟩ := residual_bounds hc ht hs (show p i≤1 by linarith)
    have d := mul_le_mul_of_nonneg_right (diag_bound hc ht hs hs') (sq_nonneg (b i))
    by_cases h : 0≤l*b i
    · have S := mul_nonneg (mul_nonneg ht hs) (sq_nonneg (b i-l*t*coeff c t*(p i)^2))
      nlinarith only [d,S,mul_le_mul_of_nonneg_left r' h]
    · have X := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) r
      nlinarith only [X,d,show 0≤t*p i*(b i)^2+l^2*t^3*(coeff c t)^2*(p i)^5 by positivity]
  have sumRes := Finset.sum_le_sum (s:=F) (fun i _ => res i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sumRes
  have B := mul_le_mul_of_nonneg_left (finite_mass F) (show 0≤l^2*t^3*(coeff c t)^2 by positivity)
  have P := quadratic_lower ht F b p
  have eq : (∑ i∈F,b i*exp (t*rad c (p i))) =
      M 0+t*M 1+(t*c+t^2/2)*M 2+ ∑ i∈F,b i*residual c t (p i) := by
    simp only [M,moment,pow_zero,pow_one,mul_one,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; unfold residual; ring
  rw [gram_form,eq]
  change M 0 ^ 2+2*t*M 1^2+2*t^2*M 2^2 ≤ _ at P
  have A₀ := sq_nonneg (M 0-l)
  have A₁ := mul_nonneg ht (sq_nonneg (M 1-l/2))
  have A₂ := sq_nonneg (t*M 2-l*(c+t/2)/2)
  have rwSum : (∑ i∈F,2*l*b i*residual c t (p i))=2*l*∑ i∈F,b i*residual c t (p i) := by simp [Finset.mul_sum,mul_assoc]
  rw [rwSum] at sumRes
  unfold upper
  nlinarith only [P,A₀,A₁,A₂,sumRes,B]

end OnePointGap

namespace OnePointGap
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal symmDiff Classical

local instance siteMeasurable : MeasurableSpace Sites := ⊤
local instance siteDiscrete : DiscreteMeasurableSpace Sites := ⟨fun _ => trivial⟩

abbrev Base := Sites → Bool
abbrev Domain := Base ⊕ Sites

def margin (i : Sites) : unitInterval := ⟨prob i.1,(prob_pos _).le,by linarith [prob_le i.1]⟩
abbrev coin (i : Sites) := bernoulliMeasure true false (margin i)
def product := Measure.infinitePi coin

def event (i : Sites) : Set Base := {x | x i = true}
theorem event_meas (i : Sites) : MeasurableSet (event i) :=
  (measurable_pi_apply (X:=fun _ : Sites => Bool) i) (measurableSet_singleton true)
theorem coin_true (i : Sites) : coin i {true} = ENNReal.ofReal (prob i.1) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem (margin i) (measurableSet_singleton true) (by simp) (by simp)]
  apply ENNReal.toReal_eq_toReal_iff' (by simp) ENNReal.ofReal_ne_top |>.mp
  simp [margin,ENNReal.toReal_ofReal (prob_pos _).le]

theorem event_prob (i : Sites) : product (event i) = ENNReal.ofReal (prob i.1) := by
  have h : event i = Set.pi (↑({i} : Finset Sites)) (fun _ => {true}) := by ext x; simp [event,Set.mem_pi]
  rw [product,h,Measure.infinitePi_pi _ (by simp)]
  simp only [Finset.prod_singleton,coin_true]

theorem inter_prob {i j : Sites} (ne : i≠j) :
    product (event i ∩ event j) = ENNReal.ofReal (prob i.1)*ENNReal.ofReal (prob j.1) := by
  have h : event i ∩ event j = Set.pi (↑({i,j} : Finset Sites)) (fun _ => {true}) := by
    ext x; simp [event,Set.mem_pi]
  rw [product,h,Measure.infinitePi_pi _ (by simp)]
  simp only [Finset.prod_insert (by simpa using ne : i∉({j}:Finset Sites)),Finset.prod_singleton,coin_true]

def joint (c : ℝ) : Measure Domain :=
  product.map Sum.inl + Measure.sum (fun i : Sites =>
    ENNReal.ofReal (c*(prob i.1)^2) • Measure.dirac (Sum.inr i))

def supp : Point → Set Domain
  | none => ∅
  | some i => {x | Sum.elim (fun b => b∈event i) (fun j => j=i) x}

theorem inr_mem {i j : Sites} : (Sum.inr j ∈ supp (some i)) = (j=i) := rfl
theorem inl_pre (i : Sites) : Sum.inl ⁻¹' supp (some i)=event i := rfl

theorem supp_meas (i : Point) : MeasurableSet (supp i) := by
  cases i with
  | none => exact MeasurableSet.empty
  | some i => exact measurableSet_sum_iff.mpr ⟨event_meas i,measurableSet_singleton i⟩

theorem joint_apply (c : ℝ) {E : Set Domain} (hE : MeasurableSet E) :
    joint c E = product (Sum.inl ⁻¹' E)+ ∑' i : Sites, if Sum.inr i∈E then ENNReal.ofReal (c*(prob i.1)^2) else 0 := by
  simp only [joint,Measure.add_apply,Measure.map_apply measurable_inl hE,Measure.sum_apply _ hE,Measure.smul_apply,
    smul_eq_mul,Measure.dirac_apply' _ hE,Set.indicator_apply,mul_ite,mul_one,mul_zero,Pi.one_apply]

theorem supp_mass {c : ℝ} (hc : 0≤c) (i : Point) :
    joint c (supp i) = ENNReal.ofReal (rad c (p i)) := by
  cases i with
  | none => simp [supp,p,rad]
  | some i =>
    rw [joint_apply c (supp_meas _),rad,show p (some i)=prob i.1 from rfl,ENNReal.ofReal_add (prob_pos i.1).le (by positivity : 0≤c*(prob i.1)^2)]
    rw [inl_pre,event_prob]
    congr 1
    calc
      _ = (if Sum.inr i∈supp (some i) then ENNReal.ofReal (c*(prob i.1)^2) else 0) :=
        tsum_eq_single i fun j ne => if_neg (fun hm => ne (show j=i from hm))
      _ = _ := if_pos (show i=i from rfl)

theorem supp_inter {c : ℝ} {i j : Point} (ne : i≠j) :
    joint c (supp i ∩ supp j) = ENNReal.ofReal (p i*p j) := by
  cases i with
  | none => simp [supp,p]
  | some i =>
    cases j with
    | none => simp [supp,p]
    | some j =>
      have n : i≠j := fun h => ne (congrArg some h)
      rw [joint_apply c ((supp_meas _).inter (supp_meas _))]
      simp only [Set.preimage_inter,inl_pre,Set.mem_inter_iff,inr_mem]
      simp [inter_prob n,show ∀ k : Sites,¬(k=i ∧ k=j) from fun _ h => n (h.1.symm.trans h.2),
        p,ENNReal.ofReal_mul (prob_pos _).le]

def site (c : ℝ) (hc : 0≤c) (i : Point) : Lp ℝ 1 (joint c) :=
  indicatorConstLp 1 (supp_meas i) (by rw [supp_mass hc]; exact ENNReal.ofReal_ne_top) (1:ℝ)

theorem site_norm {c : ℝ} (hc : 0≤c) (i : Point) : ‖site c hc i‖=rad c (p i) := by
  rw [site,norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp [Measure.real,supp_mass hc, ENNReal.toReal_ofReal (show 0≤rad c (p i) by unfold rad; positivity [(p_bounds i).1])]

theorem site_dist {c : ℝ} (hc : 0≤c) (i j : Point) : dist (site c hc i) (site c hc j)=scaledDist c i j := by
  by_cases ne : i=j
  · subst j; simp [scaledDist]
  have f (k : Point) : joint c (supp k) ≠ ∞ := by rw [supp_mass hc]; exact ENNReal.ofReal_ne_top
  have ri (k : Point) : (joint c).real (supp k) = rad c (p k) := by
    rw [Measure.real,supp_mass hc,ENNReal.toReal_ofReal]; unfold rad; positivity [(p_bounds k).1]
  have int : (joint c).real (supp i ∩ supp j)=p i*p j := by
    rw [Measure.real,supp_inter ne,ENNReal.toReal_ofReal (mul_nonneg (p_bounds i).1 (p_bounds j).1)]
  have A := measureReal_sdiff_add_inter (μ:=joint c) (s:=supp i) (supp_meas j) (f i)
  have B := measureReal_sdiff_add_inter (μ:=joint c) (s:=supp j) (supp_meas i) (f j)
  rw [Set.inter_comm, int,ri] at B
  rw [int,ri] at A
  rw [site,site,dist_indicatorConstLp_eq_norm,norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp only [norm_one,ENNReal.toReal_one,div_one,Real.rpow_one,one_mul,scaledDist,if_neg ne]
  rw [measureReal_symmDiff_eq (supp_meas i) (supp_meas j) (f i) (f j)]
  linarith only [A,B]

end OnePointGap

namespace OnePointGap
open Finset Real Filter Topology

def block (n : ℕ) : Finset Point := Finset.univ.map
  (⟨fun i : Fin ((width n)^4) => some (⟨n,i⟩ : Sites),by intro i j h; simpa using h⟩ : _ ↪ Point)
def support (n : ℕ) := insert (none : Point) (block n ∪ block (n+1))
theorem block_card (n : ℕ) : (block n).card = (width n)^4 := by simp [block]
theorem in_block_iff {n : ℕ} {i : Point} : i∈block n ↔ ∃ k : Fin ((width n)^4),i=some ⟨n,k⟩ := by
  simp [block,eq_comm]
theorem block_p {n : ℕ} {i : Point} (h : i∈block n) : p i=prob n := by
  obtain ⟨k,rfl⟩ := in_block_iff.mp h; rfl
theorem block_disjoint (n : ℕ) : Disjoint (block n) (block (n+1)) := by
  apply Finset.disjoint_left.mpr
  rintro i hi hj
  obtain ⟨k,rfl⟩ := in_block_iff.mp hi
  obtain ⟨l,h⟩ := in_block_iff.mp hj
  have z := congrArg Sigma.fst (Option.some_injective _ h)
  simp at z
theorem none_out (n : ℕ) : none∉block n := by simp [in_block_iff]

def weights (n : ℕ) (w u v : ℝ) (i : Point) := if i=none then w else
  if i∈block n then u*(prob n)^4 else v*(prob (n+1))^4

theorem block_sum (n : ℕ) {f : Point→ℝ} (C : ℝ) (hf : ∀ i∈block n,f i=C) :
    ∑ i∈block n,f i=(width n:ℝ)^4*C := by
  rw [Finset.sum_congr rfl hf,Finset.sum_const,block_card,nsmul_eq_mul,Nat.cast_pow]

theorem weights_sums (n : ℕ) (w u v : ℝ) (g : ℝ→ℝ) :
    ∑ i∈support n, weights n w u v i*g (p i) = w*g 0+u*g (prob n)+v*g (prob (n+1)) := by
  have term (k : ℕ) : (width k:ℝ)^4 * (prob k)^4 = 1 := by
    unfold prob; field_simp [show (width k:ℝ)≠0 by exact_mod_cast (width_pos k).ne']
  have hn : none∉block n ∪ block (n+1) := by simp [none_out]
  rw [support,Finset.sum_insert hn,Finset.sum_union (block_disjoint n)]
  rw [block_sum n (u*prob n^4*g (prob n)) (fun i hi => by
    have ne : i≠none := fun h => none_out _ (h ▸ hi)
    simp [weights,ne,hi,block_p hi])]
  rw [block_sum (n+1) (v*prob (n+1)^4*g (prob (n+1))) (fun i hi => by
    have ne : i≠none := fun h => none_out _ (h ▸ hi)
    have no : i∉block n := fun h => Finset.disjoint_left.mp (block_disjoint _) h hi
    simp [weights,ne,no,block_p hi])]
  simp only [weights,ite_true,eq_self,p]
  linear_combination u*g (prob n)*term n + v*g (prob (n+1))*term (n+1)

theorem squared_weights_sums (n : ℕ) (w u v : ℝ) (g : ℝ→ℝ) :
    ∑ i∈support n,g (p i)*(weights n w u v i)^2 =
      w^2*g 0+u^2*prob n^4*g (prob n)+v^2*prob (n+1)^4*g (prob (n+1)) := by
  have E (i : Point) : g (p i)*(weights n w u v i)^2 =
        weights n (w^2) (u^2*prob n^4) (v^2*prob (n+1)^4) i * g (p i) := by
    unfold weights
    split_ifs <;> ring
  simp_rw [E]
  exact weights_sums .. 

theorem weights_form (c t : ℝ) (n : ℕ) (w u v : ℝ) :
    let h := prob n
    form (support n) (weights n w u v) (gram c t) =
      w^2+2*w*(u+v)+u^2*exp (2*t*h^2)+2*u*v*exp (t*h^2)+v^2*exp (t*h^2/2)
      +u^2*h^4*diag c t h+v^2*(h/2)^4*diag c t (h/2) := by
  dsimp only
  rw [gram_form, squared_weights_sums]
  let b := weights n w u v
  have E : form (support n) b (fun i j => exp (2*t*p i*p j)) =
      ∑ i∈support n,b i*(w+u*exp (2*t*p i*prob n)+v*exp (2*t*p i*prob (n+1))) := by
    unfold form
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_assoc,←Finset.mul_sum]
    have hg := weights_sums n w u v (fun x => exp (2*t*p i*x))
    simpa only [mul_zero,Real.exp_zero,mul_one,b,mul_assoc] using congrArg (fun r => b i*r) hg
  rw [E,weights_sums n w u v (fun x => w+u*exp (2*t*x*prob n)+v*exp (2*t*x*prob (n+1)))]
  simp only [mul_zero,zero_mul,Real.exp_zero,mul_one,diag,rad,zero_pow (by decide : 2≠0),
    add_zero,sub_self,prob_succ]
  ring_nf

end OnePointGap

namespace OnePointGap
open Finset Real Filter Topology

def scaledResidual (c t h : ℝ) := residual c t h / h^2
def tailTerm (a h : ℝ) := (exp (a*h^2)-(1+a*h^2+(a*h^2)^2/2))/h^4

theorem residual_limit {c t : ℝ} (hc : 0≤c) (ht : 0≤t) :
    Tendsto (fun n => scaledResidual c t (prob n)) atTop (𝓝 0) := by
  have r (n : ℕ) := residual_bounds hc ht (prob_pos n).le (show prob n≤1 by linarith [prob_le n])
  have bound (n : ℕ) : scaledResidual c t (prob n) ≤ t^2*prob n*coeff c t := by
    rw [scaledResidual, div_le_iff₀ (pow_pos (prob_pos _) 2)]
    linarith only [show t^2*prob n^3*coeff c t=t^2*prob n*coeff c t*prob n^2 by ring,(r n).2]
  apply squeeze_zero (fun n => div_nonneg (r n).1 (sq_nonneg _)) bound
  simpa using (prob_limit.const_mul (t^2)).mul_const (coeff c t)

theorem tail_limit {a : ℝ} (ha : 0≤a) :
    Tendsto (fun n => tailTerm a (prob n)) atTop (𝓝 0) := by
  have r (n : ℕ) := exp_tail (mul_nonneg ha (sq_nonneg (prob n))) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at r
  have lo (n : ℕ) : 0≤tailTerm a (prob n) := by
    exact div_nonneg (by linarith [(r n).1]) (by positivity)
  have up (n : ℕ) : tailTerm a (prob n) ≤ a^3*prob n^2*exp (a*prob n^2) := by
    rw [tailTerm,div_le_iff₀ (pow_pos (prob_pos _) 4)]
    nlinarith only [(r n).2]
  apply squeeze_zero lo up
  simpa [Real.exp_eq_exp_ℝ] using ((prob_limit.pow 2).const_mul (a^3)).mul (((prob_limit.pow 2).const_mul a).exp)

def testWeights (l : ℝ) (n : ℕ) := weights n (1+l/(prob n)^2) (l/(prob n)^2) (-2*l/(prob n)^2)
def testValue (c t l : ℝ) (n : ℕ) :=
  ∑ i∈support n,testWeights l n i*exp (t*rad c (p i))
def testEnergy (c t l : ℝ) (n : ℕ) := form (support n) (testWeights l n) (gram c t)

theorem test_value_limit {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (l : ℝ) :
    Tendsto (testValue c t l) atTop (𝓝 (1+l*(t*c+t^2/2)/2)) := by
  have eq (n : ℕ) : testValue c t l n = 1+l*(t*c+t^2/2)/2+
      l*(scaledResidual c t (prob n) - scaledResidual c t (prob (n+1))/2) := by
    rw [testValue,testWeights,weights_sums _ _ _ _ (fun x => exp (t*rad c x))]
    simp only [scaledResidual,residual,prob_succ]
    simp only [rad,zero_pow (by decide : 2≠0),mul_zero,zero_add,Real.exp_zero,mul_one]
    field_simp [(prob_pos n).ne']
    ring
  simp_rw [show testValue c t l=(fun n => 1+l*(t*c+t^2/2)/2+
      l*(scaledResidual c t (prob n)-scaledResidual c t (prob (n+1))/2)) from funext eq]
  have R := residual_limit hc ht
  have S := R.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using ((R.sub (S.div_const 2)).const_mul l).const_add (1+l*(t*c+t^2/2)/2)

theorem test_energy_limit {c t : ℝ} (ht : 0≤t) (l : ℝ) :
    Tendsto (testEnergy c t l) atTop (𝓝 (1+l^2*t^2/2)) := by
  have eq (n : ℕ) : testEnergy c t l n = 1+l^2*t^2/2+
      l^2*(tailTerm (2*t) (prob n)-4*tailTerm t (prob n)+4*tailTerm (t/2) (prob n)+
        diag c t (prob n)+diag c t (prob n/2)/4) := by
    rw [testEnergy,testWeights,weights_form]
    unfold tailTerm
    simp only [show t/2*prob n^2=t*prob n^2/2 by ring]
    field_simp [(prob_pos n).ne']
    ring
  rw [show testEnergy c t l = _ from funext eq]
  have Z : ContinuousAt (diag c t) 0 := by unfold diag rad; fun_prop
  have Z0 : diag c t 0=0 := by simp [diag,rad]
  have R := Z.tendsto.comp prob_limit
  have S := Z.tendsto.comp (show Tendsto (fun n => prob n/2) atTop (𝓝 0) by simpa using prob_limit.div_const 2)
  rw [Z0] at R S
  have T := (tail_limit (mul_nonneg (by norm_num : (0:ℝ)≤2) ht)).sub ((tail_limit ht).const_mul 4)
  have U := T.add ((tail_limit (div_nonneg ht (by norm_num : (0:ℝ)≤2))).const_mul 4)
  simpa [Function.comp_def] using ((((U.add R).add (S.div_const 4)).const_mul (l^2)).const_add (1+l^2*t^2/2))

end OnePointGap

namespace OnePointGap
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

theorem site_none {c : ℝ} (hc : 0≤c) : site c hc none=0 := by simp [site,supp,indicatorConstLp_empty]

theorem separated {c : ℝ} (hc : 0≤c) {i j : Point} (h : i≠j) :
    p i ≤ dist (site c hc i) (site c hc j) := by
  rw [site_dist,scaledDist,ite_eq_right_iff.mpr (fun he => (h he).elim)]
  unfold rad
  have H := mul_nonneg (p_bounds j).1 (show 0≤1-2*p i by linarith [(p_bounds i).2])
  nlinarith [mul_nonneg hc (sq_nonneg (p i)),mul_nonneg hc (sq_nonneg (p j))]

theorem site_injective {c : ℝ} (hc : 0≤c) : Function.Injective (site c hc) := by
  intro i j eq
  by_contra ne
  have A := separated hc ne
  have B := separated hc (Ne.symm ne)
  rw [eq,dist_self] at A B
  cases i with
  | some i => exact (prob_pos i.1).not_ge A
  | none => cases j with
    | none => exact ne rfl
    | some j => exact (prob_pos j.1).not_ge B

def compactSet (c : ℝ) (hc : 0≤c) := Set.range (site c hc)

theorem cofinite_levels : Tendsto (fun i : Sites => i.1) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro n
  rw [Filter.eventually_cofinite]
  apply ((Finset.range n).sigma (fun k => (Finset.univ : Finset (Fin ((width k)^4))))).finite_toSet.subset
  intro i hi
  simpa using (lt_of_not_ge hi)

theorem sites_zero {c : ℝ} (hc : 0≤c) :
    Tendsto (fun i : Sites => site c hc (some i)) cofinite (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have cont : ContinuousAt (rad c) 0 := by unfold rad; fun_prop
  have h := cont.tendsto.comp (prob_limit.comp cofinite_levels)
  simpa [Function.comp_def,site_norm,p,rad] using h

theorem set_compact {c : ℝ} (hc : 0≤c) : IsCompact (compactSet c hc) := by
  have E : compactSet c hc=insert 0 (Set.range fun i : Sites => site c hc (some i)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; cases i with
      | none => exact Or.inl (site_none _)
      | some i => exact Or.inr ⟨i,rfl⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨none,site_none _⟩
      · exact ⟨some i,rfl⟩
  rw [E]
  exact (sites_zero hc).isCompact_insert_range_of_cofinite

theorem unique_accumulation {c : ℝ} (hc : 0≤c) (x : Lp ℝ 1 (joint c)) :
    AccPt x (𝓟 (compactSet c hc)) ↔ x=0 := by
  constructor
  · intro hx
    have mem : x∈compactSet c hc := (set_compact hc).isClosed.closure_subset
      (mem_closure_iff_clusterPt.mpr hx.clusterPt)
    obtain ⟨i,rfl⟩ := mem
    cases i with
    | none => exact site_none hc
    | some i =>
      obtain ⟨y,⟨yb,j,hy⟩,ne⟩ := accPt_iff_nhds.mp hx (Metric.ball _ (prob i.1)) (Metric.ball_mem_nhds _ (prob_pos _))
      subst y
      have h : some i≠j := fun eq => ne (congrArg (site c hc) eq.symm)
      have S := separated hc h
      rw [Metric.mem_ball,dist_comm] at yb
      exact (not_lt_of_ge S yb).elim
  · rintro rfl
    apply accPt_iff_nhds.mpr
    intro U hU
    let f (n : ℕ) : Sites := ⟨n, ⟨0,pow_pos (width_pos n) 4⟩⟩
    have inj : Function.Injective f := fun _ _ eq => congrArg Sigma.fst eq
    have T := (sites_zero hc).comp inj.tendsto_cofinite
    have ev := T.eventually hU
    rw [Nat.cofinite_eq_atTop] at ev
    obtain ⟨n,hn⟩ := ev.exists
    refine ⟨site c hc (some (f n)),⟨hn,⟨some (f n),rfl⟩⟩,?_⟩
    rw [←site_none hc]
    intro eq
    have bad := site_injective hc eq
    contradiction

end OnePointGap

namespace OnePointGap
open Finset Real Filter Topology
open scoped ENNReal

variable {I J : Type*}
def kernel (d : I→I→ℝ) (t : ℝ) (i j : I) := exp (-(t*d i j))
def ratios (S : Set I) (d : I→I→ℝ) (t : ℝ) : Set ℝ :=
  {r | r=0 ∨ ∃ (F : Finset I) (a : I→ℝ), (↑F:Set I)⊆S ∧ 0<form F a (kernel d t) ∧
    r=(∑ i∈F,a i)^2 / form F a (kernel d t)}
def magnitude [PseudoMetricSpace I] (S : Set I) (t : ℝ) := sSup (ratios S dist t)

theorem ratios_embed (e : I ↪ J) (S : Set I) (d : J→J→ℝ) (t : ℝ) :
    ratios (e '' S) d t = ratios S (fun i j => d (e i) (e j)) t := by
  classical
  have sums (F : Finset I) (a : J→ℝ) : ∑ j∈F.map e,a j = ∑ i∈F,a (e i) := by simp
  have forms (F : Finset I) (a : J→ℝ) : form (F.map e) a (kernel d t) =
      form F (fun i => a (e i)) (kernel (fun i j => d (e i) (e j)) t) := by simp [form,kernel]
  ext r
  constructor
  · rintro (rfl|⟨F,a,hF,he,hr⟩)
    · exact Or.inl rfl
    · let G := F.preimage e e.injective.injOn
      have eq : G.map e = F := by
        ext j
        constructor
        · rintro hj; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj; exact Finset.mem_preimage.mp hi
        · intro hj; obtain ⟨i,_,hi⟩ := hF hj
          exact Finset.mem_map.mpr ⟨i,Finset.mem_preimage.mpr (hi ▸ hj),hi⟩
      refine Or.inr ⟨G,fun i => a (e i),?_,?_,?_⟩
      · intro i hi; obtain ⟨j,hj,eq'⟩ := hF (Finset.mem_preimage.mp hi)
        exact e.injective eq' ▸ hj
      · simpa only [←eq,forms] using he
      · simpa only [←eq,sums,forms] using hr
  · rintro (rfl|⟨F,a,hF,he,hr⟩)
    · exact Or.inl rfl
    · let b (j : J) := if h : j∈Set.range e then a h.choose else 0
      have bE (i : I) : b (e i)=a i := by
        unfold b; rw [dif_pos (Set.mem_range_self i)]
        exact congrArg a (e.injective (Exists.choose_spec (Set.mem_range_self i)))
      refine Or.inr ⟨F.map e,b,?_,?_,?_⟩
      · intro j hj; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj; exact ⟨i,hF hi,rfl⟩
      · simpa only [forms,bE] using he
      · simpa only [sums,forms,bE] using hr

theorem conjugate_form (c t : ℝ) (F : Finset Point) (b : Point→ℝ) :
    form F (fun i => b i*exp (t*rad c (p i))) (kernel (scaledDist c) t) = form F b (gram c t) := by
  unfold form kernel
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [conjugacy, Real.exp_neg,Real.exp_neg]
  field_simp

def gramRatios (S : Set Point) (c t : ℝ) : Set ℝ :=
  {r | r=0 ∨ ∃ (F : Finset Point) (b : Point→ℝ), (↑F:Set Point)⊆S ∧ 0<form F b (gram c t) ∧
    r=(∑ i∈F,b i*exp (t*rad c (p i)))^2 / form F b (gram c t)}
theorem ratios_eq_gram (S : Set Point) (c t : ℝ) :
    ratios S (scaledDist c) t = gramRatios S c t := by
  ext r
  constructor
  · rintro (rfl|⟨F,a,hF,he,hr⟩)
    · exact Or.inl rfl
    · let b (i : Point) := a i / exp (t*rad c (p i))
      have E (i : Point) : b i*exp (t*rad c (p i)) = a i := by simp [b]
      have h := conjugate_form c t F b
      simp only [E] at h
      exact Or.inr ⟨F,b,hF,h ▸ he,by simpa only [E,←h] using hr⟩
  · rintro (rfl|⟨F,b,hF,he,hr⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨F,_,hF,by rwa [conjugate_form c t F b],by rwa [conjugate_form c t F b]⟩

theorem guide {c : ℝ} (hc : 0≤c) (S : Set Point) (t : ℝ) :
    ratios (site c hc '' S) dist t=gramRatios S c t := by
  let e : Point ↪ _ := ⟨site c hc,site_injective hc⟩
  have H := ratios_embed e S dist t
  change ratios (site c hc '' S) dist t = ratios S (fun i j => dist (site c hc i) (site c hc j)) t at H
  simp_rw [site_dist] at H
  exact H.trans (ratios_eq_gram S c t)

theorem ratio_bound {M E U : ℝ} (hE : 0<E) (hU : 0<U) (h : ∀ l : ℝ,2*l*M≤E+l^2*U) :
    M^2/E ≤ U := by
  have H := h (M/U)
  field_simp [hU.ne'] at H
  rw [div_le_iff₀ hE]
  nlinarith only [H]

theorem gram_upper {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (S : Set Point) :
    upper c t ∈ upperBounds (gramRatios S c t) := by
  have u : 0<upper c t := by unfold upper; positivity
  rintro r (rfl|⟨F,b,_,he,rfl⟩)
  · exact u.le
  · exact ratio_bound he u (signed_upper hc ht F b)

theorem ratios_bounded {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (S : Set Point) :
    BddAbove (ratios (site c hc '' S) dist t) := by
  rw [guide]; exact ⟨_,gram_upper hc ht S⟩

theorem full_upper {c t : ℝ} (hc : 0≤c) (ht : 0≤t) :
    magnitude (compactSet c hc) t ≤ upper c t := by
  rw [magnitude,compactSet,←Set.image_univ,guide]
  exact csSup_le ⟨0,Or.inl rfl⟩ (gram_upper hc ht _)

theorem full_lower {c t : ℝ} (hc : 0≤c) (ht : 0<t) :
    1+(c+t/2)^2/2 ≤ magnitude (compactSet c hc) t := by
  let l := (c+t/2)/t
  have E := test_energy_limit (c:=c) ht.le l
  have V := test_value_limit hc ht.le l
  have U : 0<1+l^2*t^2/2 := by positivity
  have bound : ∀ᶠ n in atTop, 2*testValue c t l n-testEnergy c t l n≤magnitude (compactSet c hc) t := by
    filter_upwards [E.eventually (eventually_gt_nhds U)] with n hn
    let v := testValue c t l n
    let d := testEnergy c t l n
    have H : v^2/d ∈ gramRatios Set.univ c t :=
      Or.inr ⟨support n,testWeights l n,Set.subset_univ _,hn,rfl⟩
    rw [magnitude,compactSet,←Set.image_univ,guide]
    apply le_trans _ (le_csSup ⟨_,gram_upper hc ht.le _⟩ H)
    change 2*v-d ≤ v^2/d
    apply (le_div_iff₀ hn).mpr
    nlinarith [sq_nonneg (v-d)]
  have result := le_of_tendsto ((V.const_mul 2).sub E) bound
  have eq : 2*(1+l*(t*c+t^2/2)/2)-(1+l^2*t^2/2) = 1+(c+t/2)^2/2 := by
    unfold l; field_simp [ht.ne']; ring
  rwa [eq] at result

theorem full_limit {c : ℝ} (hc : 0≤c) :
    Tendsto (magnitude (compactSet c hc)) (𝓝[>] 0) (𝓝 (1+c^2/2)) := by
  have A : Continuous (fun t : ℝ => 1+(c+t/2)^2/2) := by fun_prop
  have B : Continuous (upper c) := by unfold upper coeff; fun_prop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun t : ℝ => 1+(c+t/2)^2/2) (h:=upper c)
  · simpa using (A.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · simpa [upper] using (B.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact full_lower hc ht
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact full_upper hc (le_of_lt ht)

end OnePointGap

namespace OnePointGap
open Finset Real Filter Topology MeasureTheory
open scoped ENNReal

def factor (c t : ℝ) := (1+c)*exp (t*(1+c))
def sampleUpper (S : Finset Point) (c t : ℝ) := 1+t*(factor c t)^2*∑ i∈S,p i

theorem finite_signed {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (F : Finset Point) (b : Point→ℝ) (l : ℝ) :
    2*l*(∑ i∈F,b i*exp (t*rad c (p i))) ≤ form F b (gram c t)+l^2*sampleUpper F c t := by
  have res (i : Point) :
      2*l*b i*(exp (t*rad c (p i))-1) ≤ diag c t (p i)*(b i)^2+l^2*t*(factor c t)^2*p i := by
    let h := p i
    have hs : 0≤h := (p_bounds i).1
    have hs' : h≤1 := by linarith [(p_bounds i).2,show h=p i by rfl]
    have hr : 0≤rad c h := by unfold rad; positivity
    have z := exp_tail (mul_nonneg ht hr) 1
    norm_num [Finset.sum_range_succ] at z
    have H : t*rad c h ≤ t*h*(1+c) := by
      unfold rad; nlinarith [(mul_nonneg (mul_nonneg (mul_nonneg ht hc) hs) (sub_nonneg.mpr hs'))]
    have H' : t*rad c h ≤ t*(1+c) := by nlinarith [mul_nonneg (mul_nonneg ht (show 0≤1+c by linarith)) (sub_nonneg.mpr hs')]
    have lim : exp (t*rad c h)-1 ≤ t*h*factor c t := by
      have e := mul_le_mul H (Real.exp_le_exp.mpr H') (Real.exp_pos _).le (by positivity)
      unfold factor; nlinarith only [z.2,e]
    have d := mul_le_mul_of_nonneg_right (diag_bound hc ht hs (p_bounds i).2) (sq_nonneg (b i))
    change 2*l*b i*(exp (t*rad c h)-1) ≤ diag c t h*(b i)^2+l^2*t*(factor c t)^2*h
    by_cases sign : 0≤l*b i
    · have sq := mul_nonneg (mul_nonneg ht hs) (sq_nonneg (b i-l*factor c t))
      nlinarith only [d,mul_le_mul_of_nonneg_left lim sign,sq]
    · have s := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge sign) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hr)))
      nlinarith only [s,d,show 0≤t*h*(b i)^2+l^2*t*(factor c t)^2*h by positivity]
  have R := Finset.sum_le_sum (s:=F) fun i _ => res i
  have P := quadratic_lower ht F b p
  have NN₁ : 0≤2*t*(moment F b p 1)^2 := by positivity
  have NN₂ : 0≤2*t^2*(moment F b p 2)^2 := by positivity
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,moment,pow_zero,mul_one] at R P
  have E : (∑ i∈F,2*l*b i*(exp (t*rad c (p i))-1)) =
      2*l*(∑ i∈F,b i*exp (t*rad c (p i)))-2*l*∑ i∈F,b i := by
    simp [Finset.mul_sum,←Finset.sum_sub_distrib,mul_sub,mul_assoc]
  rw [E] at R
  rw [gram_form,sampleUpper]
  change 0≤2*t*(∑ i∈F,b i*p i^1)^2 at NN₁
  change 0≤2*t^2*(∑ i∈F,b i*p i^2)^2 at NN₂
  nlinarith only [P,R,NN₁,NN₂,sq_nonneg ((∑ i∈F,b i)-l)]

theorem finite_gram_upper {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (S : Finset Point) :
    sampleUpper S c t ∈ upperBounds (gramRatios (↑S) c t) := by
  have sup (F : Finset Point) : 0<sampleUpper F c t := by
    unfold sampleUpper; positivity [Finset.sum_nonneg (s:=F) (fun i _ => (p_bounds i).1)]
  rintro r (rfl|⟨F,b,hF,he,rfl⟩)
  · exact (sup _).le
  · apply le_trans (ratio_bound he (sup F) (finite_signed hc ht F b))
    unfold sampleUpper
    have sub := Finset.sum_le_sum_of_subset_of_nonneg (show F⊆S from hF) (fun i _ _ => (p_bounds i).1)
    exact add_le_add_right (mul_le_mul_of_nonneg_left sub (by positivity)) _

theorem ratios_mono {I : Type*} {S T : Set I} (h : S⊆T) (d : I→I→ℝ) (t : ℝ) :
    ratios S d t ⊆ ratios T d t := by
  rintro r (rfl|⟨F,a,hF,hE,hr⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨F,a,hF.trans h,hE,hr⟩

theorem singleton_test {I : Type*} [PseudoMetricSpace I] {S : Set I} (h : S.Nonempty) (t : ℝ) :
    1∈ratios S dist t := by
  obtain ⟨i,hi⟩ := h
  refine Or.inr ⟨{i},fun _ => 1,by simpa using hi,?_,?_⟩ <;> simp [form,kernel]

theorem finite_limit {c : ℝ} (hc : 0≤c) (S : Finset (Lp ℝ 1 (joint c))) (hS : (↑S:Set _)⊆compactSet c hc)
    (hn : S.Nonempty) : Tendsto (magnitude (↑S : Set (Lp ℝ 1 (joint c)))) (𝓝[>] 0) (𝓝 1) := by
  let F := S.preimage (site c hc) (site_injective hc).injOn
  have eq : site c hc '' (↑F:Set Point)=(↑S:Set _) := by
    rw [Finset.coe_preimage,Set.image_preimage_eq_inter_range]
    exact Set.inter_eq_left.mpr hS
  have upperBound {t : ℝ} (ht : 0<t) : magnitude (↑S : Set (Lp ℝ 1 (joint c))) t ≤ sampleUpper F c t := by
    rw [magnitude,←eq,guide]
    exact csSup_le ⟨0,Or.inl rfl⟩ (finite_gram_upper hc ht.le F)
  have lowerBound {t : ℝ} (ht : 0<t) : 1≤magnitude (↑S : Set (Lp ℝ 1 (joint c))) t := by
    apply le_csSup _ (singleton_test (Finset.coe_nonempty.mpr hn) t)
    rw [←eq]; exact ratios_bounded hc ht.le _
  have C : Continuous (sampleUpper F c) := by unfold sampleUpper factor; fun_prop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => (1:ℝ)) (h:=sampleUpper F c)
  · exact tendsto_const_nhds
  · simpa [sampleUpper] using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact lowerBound ht
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact upperBound ht

theorem small_scale_gap (L : ℝ) (hL : 1<L) :
    ∃ (c : ℝ) (hc : 0≤c) (K : Set (Lp ℝ 1 (joint c))), K.Countable ∧ IsCompact K ∧
      (∀ x, AccPt x (𝓟 K) ↔ x=0) ∧
      (∀ t>0, BddAbove (ratios K dist t)) ∧
      (∀ x r, IsCompact (K ∩ Metric.closedBall x r) ∧ ∀ t>0, BddAbove (ratios (K ∩ Metric.closedBall x r) dist t)) ∧
      Tendsto (magnitude K) (𝓝[>] 0) (𝓝 L) ∧
      ∀ F : Finset (Lp ℝ 1 (joint c)), (↑F:Set _)⊆K → F.Nonempty → Tendsto (magnitude (↑F : Set (Lp ℝ 1 (joint c)))) (𝓝[>] 0) (𝓝 1) := by
  let c := sqrt (2*(L-1))
  have hc : 0≤c := sqrt_nonneg _
  have lim : 1+c^2/2=L := by
    have z := Real.sq_sqrt (show 0≤2*(L-1) by linarith); unfold c; linarith
  have allBound (t : ℝ) (ht : 0<t) : BddAbove (ratios (compactSet c hc) dist t) := by
    rw [compactSet,←Set.image_univ]; exact ratios_bounded hc ht.le _
  refine ⟨c,hc,compactSet c hc,Set.countable_range _,set_compact hc,unique_accumulation hc,allBound,?_,?_,finite_limit hc⟩
  · intro x r
    exact ⟨(set_compact hc).inter_right Metric.isClosed_closedBall, fun t ht =>
      (allBound t ht).mono (ratios_mono Set.inter_subset_left dist t)⟩
  · simpa only [lim] using full_limit hc

end OnePointGap
