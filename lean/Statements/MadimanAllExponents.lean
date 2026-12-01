module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section
noncomputable section
namespace FirstMagnitude
open Matrix Finset Filter Set Topology
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem schur_exponential (H : Matrix ι ι ℝ) (hH : H.PosSemidef) :
    (Matrix.of fun i j => Real.exp (H i j)-1).PosSemidef := by
  let P (r : ℝ) (k : ℕ) : Matrix ι ι ℝ := Matrix.of fun i j => (1+r*H i j)^k-1
  have powers (r : ℝ) (hr : 0≤r) (k : ℕ) : (P r k).PosSemidef := by
    induction k with
    | zero =>
      have eq : P r 0=0 := by ext;simp [P]
      rw [eq]
      exact .zero
    | succ k ih =>
      have step : P r (k+1)=P r k+r • H+(P r k ⊙ (r • H)) := by
        ext i j
        simp [P,pow_succ,Matrix.hadamard_apply]
        ring
      rw [step]
      exact (ih.add (hH.smul hr)).add (ih.hadamard (hH.smul hr))
  apply Matrix.posSemidef_is_closed.mem_of_tendsto (f:=fun n : ℕ => P (n:ℝ)⁻¹ n) (b:=atTop) _ (.of_forall fun n => powers _ (by positivity) n)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa [P,div_eq_mul_inv,mul_comm] using (Real.tendsto_one_add_div_pow_exp (H i j)).sub_const 1
variable {X : Type*} [PseudoMetricSpace X]
def energy (K : ι→ι→ℝ) (a : ι→ℝ) := ∑ i,∑ j,a i*a j*K i j
def energyBound (S : Set X) (C : ℝ) := ∀ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ), (∀ i,p i∈S) →
    energy (fun i j => dist (p i) (p j)) a≤C*(∑ i,a i)^2
def ratios (S : Set X) (t : ℝ) : Set ℝ := {r | r=0 ∨ ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ ∑ i,a i=1 ∧ 0<energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a ∧
  r=(energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a)⁻¹}
def magnitude (S : Set X) (t : ℝ) := sSup (ratios S t)
theorem energy_quad (M : Matrix ι ι ℝ) (a : ι→ℝ) : energy M a=a ⬝ᵥ (M *ᵥ a) := by
  simp only [energy,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring
theorem energy_constant (c : ℝ) (a : ι→ℝ) : energy (fun _ _ => c) a=c*(∑ i,a i)^2 := by
  unfold energy
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring
theorem energy_scale_sub (K L : ι→ι→ℝ) (r : ℝ) (a : ι→ℝ) :
    energy (fun i j => r*K i j-L i j) a=r*energy K a-energy L a := by
  simp only [energy,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring
theorem exponential_bound {S : Set X} {C : ℝ} (hC : energyBound S C) {t : ℝ} (ht : 0≤t)
    {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hS : ∀ i,p i∈S) :
    (∑ i,a i)^2 ≤ Real.exp (t*C)*energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a := by
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => C-dist (p i) (p j)
  have hH : H.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [H,Matrix.conjTranspose_apply,dist_comm]
    · intro w
      rw [star_trivial,←energy_quad]
      have eq := energy_scale_sub (fun _ _ : Fin n => (1:ℝ)) (fun i j => dist (p i) (p j)) C w
      simp only [energy_constant,one_mul,mul_one] at eq
      change 0 ≤ energy (fun i j => C-dist (p i) (p j)) w
      rw [eq]
      linarith only [hC n p w hS]
  have h := (schur_exponential _ (hH.smul ht)).dotProduct_mulVec_nonneg a
  rw [star_trivial,←energy_quad] at h
  change 0≤energy (fun i j => Real.exp (t*(C-dist (p i) (p j)))-1) a at h
  simp_rw [mul_sub,sub_eq_add_neg,Real.exp_add] at h
  have eq := energy_scale_sub (fun i j => Real.exp (-(t*dist (p i) (p j)))) (fun _ _ => 1) (Real.exp (t*C)) a
  simp only [energy_constant,one_mul] at eq
  simp only [←sub_eq_add_neg] at h
  linarith only [eq,h]
theorem magnitude_upper {S : Set X} {C : ℝ} (hC : energyBound S C) {t : ℝ} (ht : 0≤t) :
    magnitude S t ≤ Real.exp (t*C) := by
  apply csSup_le (s:=ratios S t) ⟨0,Or.inl rfl⟩
  rintro x (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
  · exact (Real.exp_pos _).le
  · have hi := exponential_bound hC ht p a hp
    rw [hm,one_pow] at hi
    rwa [inv_eq_one_div,div_le_iff₀ he]
end FirstMagnitude
namespace FirstMagnitude
open MeasureTheory Finset Set
variable {ι : Type*} [Fintype ι]
abbrev interval (a b : ℝ) := volume.restrict (Ioc a b)
def cut (x s : ℝ) : ℝ := if x<s then 1 else 0
def cumulative (w x : ι→ℝ) (s : ℝ) := ∑ i,w i*cut (x i) s
theorem cut_integrable (a b x : ℝ) : Integrable (cut x) (interval a b) := by
  exact (integrable_const (1:ℝ)).indicator measurableSet_Ioi
theorem separation {a b x y : ℝ} (hx : x∈Set.Icc a b) (hy : y∈Set.Icc a b) :
    (∫ s,(cut x s-cut y s)^2 ∂interval a b)=|x-y| := by
  have ordered {x y : ℝ} (ax : a≤x) (yb : y≤b) (xy : x≤y) :
      (∫ s,(cut x s-cut y s)^2 ∂interval a b)=y-x := by
    have eq : (fun s => (cut x s-cut y s)^2)=(Ioc x y).indicator (fun _ => (1:ℝ)) := by
      funext s
      by_cases l : x<s <;> by_cases r : y<s <;> simp [cut,Set.indicator,l,r,Set.mem_Ioc] <;> grind
    rw [eq,integral_indicator measurableSet_Ioc,setIntegral_const]
    simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc ax yb),Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr xy)]
  rcases le_total x y with h|h
  · rw [ordered hx.1 hy.2 h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · simp_rw [sub_sq_comm (cut x _) (cut y _)]
    rw [ordered hy.1 hx.2 h,abs_of_nonneg (sub_nonneg.mpr h)]
theorem cumulative_integrable (a b : ℝ) (w x : ι→ℝ) : Integrable (cumulative w x) (interval a b) :=
  integrable_finsetSum _ fun i _ => (cut_integrable _ _ _).const_mul _
theorem cumulative_sq_integrable (a b : ℝ) (w x : ι→ℝ) :
    Integrable (fun s => (cumulative w x s)^2) (interval a b) := by
  have h := cumulative_integrable a b w x
  simp_rw [pow_two]
  apply h.bdd_mul h.aestronglyMeasurable
  apply Filter.Eventually.of_forall (p:= fun s => ‖cumulative w x s‖ ≤ ∑ i,‖w i‖)
  intro s
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  by_cases e : x i<s <;> simp [cut,e]
theorem energy_cuts (w x : ι→ℝ) (s : ℝ) :
    energy (fun i j => (cut (x i) s-cut (x j) s)^2) w =
    2*((∑ i,w i)*cumulative w x s-(cumulative w x s)^2) := by
  have power (i : ι) : (cut (x i) s)^2=cut (x i) s := by by_cases h : x i<s <;> simp [cut,h]
  have term (i j : ι) : w i*w j*(cut (x i) s-cut (x j) s)^2 =
      (w i*cut (x i) s)*w j+w i*(w j*cut (x j) s)-2*(w i*cut (x i) s)*(w j*cut (x j) s) := by
    nlinarith only [congrArg (fun z : ℝ => w i*w j*z) (power i),congrArg (fun z : ℝ => w i*w j*z) (power j)]
  unfold energy cumulative
  simp_rw [term,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  ring
theorem line_energy {a b : ℝ} (w x : ι→ℝ) (hx : ∀ i,x i∈Set.Icc a b) :
    energy (fun i j => |x i-x j|) w =
    2*((∑ i,w i)*(∫ s,cumulative w x s ∂interval a b)-
      ∫ s,(cumulative w x s)^2 ∂interval a b) := by
  let m := interval a b
  have hsep (i j : ι) : Integrable (fun s => (cut (x i) s-cut (x j) s)^2) m := by
    let f (s : ℝ) := cut (x i) s-cut (x j) s
    have hf : Integrable f m := (cut_integrable _ _ _).sub (cut_integrable _ _ _)
    simp only [pow_two]
    apply hf.bdd_mul hf.aestronglyMeasurable
    apply Filter.Eventually.of_forall (p:=fun s => ‖f s‖≤1)
    intro s
    by_cases l : x i<s <;> by_cases r : x j<s <;> simp [f,cut,l,r]
  have h (i j : ι) : Integrable (fun s => w i*w j*(cut (x i) s-cut (x j) s)^2) m := (hsep i j).const_mul _
  have swap :
      (∫ s, energy (fun i j => (cut (x i) s-cut (x j) s)^2) w ∂m) = energy (fun i j => |x i-x j|) w := by
    unfold energy
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => h i j]
    dsimp only [m]
    simp_rw [integral_const_mul,separation (hx _) (hx _)]
  rw [←swap]
  simp_rw [energy_cuts]
  rw [integral_const_mul,integral_sub ((cumulative_integrable _ _ _ _).const_mul _) (cumulative_sq_integrable _ _ _ _),integral_const_mul]
end FirstMagnitude
namespace FirstMagnitude
open MeasureTheory Set Finset Filter
variable {ι : Type*} [Fintype ι]
theorem line_exact_deficit {a b : ℝ} (hab : a≤b) (w x : ι→ℝ) (hx : ∀ i,x i∈Set.Icc a b) :
    (b-a)/2*(∑ i,w i)^2 - energy (fun i j => |x i-x j|) w =
      2*(∫ s,(cumulative w x s-(∑ i,w i)/2)^2 ∂interval a b) := by
  let μ := interval a b
  let m := ∑ i,w i
  let f := cumulative w x
  have h1 : Integrable f μ := cumulative_integrable a b w x
  have h2 : Integrable (fun s => (f s)^2) μ := cumulative_sq_integrable a b w x
  have hs : Integrable (fun s => (f s)^2-m*f s) μ := h2.sub (h1.const_mul _)
  have e (s : ℝ) : (f s-m/2)^2=(f s)^2-m*f s+(m/2)^2 := by ring
  change (b-a)/2*m^2-_ = 2*∫ s,(f s-m/2)^2 ∂μ
  simp_rw [e]
  rw [integral_add hs (integrable_const _),integral_sub h2 (h1.const_mul m),integral_const_mul,integral_const,
    line_energy w x hx,smul_eq_mul,show μ.real univ=b-a by simp [μ,interval,Measure.real,Real.volume_Ioc,hab]]
  dsimp [f,μ,m]
  ring
theorem interval_identity {a b : ℝ} (hab : a≤b) :
    (∫ s,s ∂interval a b)=(b^2-a^2)/2 := by
  rw [←intervalIntegral.integral_of_le hab]
  exact integral_id
theorem weighted_cut_interval {a b x : ℝ} (hx : x∈Set.Icc a b) :
    (∫ s,s*cut x s ∂interval a b)=(b^2-x^2)/2 := by
  have eq : (fun s : ℝ => s*cut x s)=(Ioi x).indicator (fun s => s) := by
    funext s
    by_cases h : x<s <;> simp [Set.indicator,cut,h]
  have sub : Ioi x∩Ioc a b=Ioc x b := by ext; simp [Set.mem_Ioc];grind
  rw [eq,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,sub]
  exact interval_identity hx.2
end FirstMagnitude
namespace RectangleDirections
open Real MeasureTheory Set intervalIntegral
open scoped Real
def proj (s : ℝ) (z : ℂ) := z.re*cos s+z.im*sin s
theorem proj_sub (s : ℝ) (x y : ℂ) : proj s (x-y)=proj s x-proj s y := by simp [proj];ring
theorem proj_polar (s : ℝ) (x : ℂ) : proj s x=‖x‖*cos (s-x.arg) := by
  rw [cos_sub,mul_add,←mul_assoc,←mul_assoc]
  unfold proj
  nlinarith only [congrArg (fun z : ℝ => z*cos s) (Complex.norm_mul_cos_arg x),congrArg (fun z : ℝ => z*sin s) (Complex.norm_mul_sin_arg x)]
theorem integral_abs_cos (t : ℝ) : (∫ s in t..t+π, |cos s|)=2 := by
  have period : Function.Periodic (fun s : ℝ => |cos s|) π := fun s => by simp
  rw [period.intervalIntegral_add_eq t (-(π/2)),show -(π/2)+π=π/2 by ring]
  have eq : (∫ s in -(π/2)..π/2, |cos s|)=∫ s in -(π/2)..π/2,cos s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have m : s∈Set.Icc (-(π/2)) (π/2) := by simpa [uIcc_of_le (by linarith [pi_pos] : -(π/2)≤π/2)] using hs
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc (by simpa [neg_div] using m))
  norm_num [eq,integral_cos]
theorem absolute_average (z : ℂ) : (∫ s in (0:ℝ)..π, |proj s z|)=2*‖z‖ := by
  simp_rw [proj_polar,abs_mul,abs_of_nonneg (norm_nonneg _)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right (f:=fun s=>|cos s|)]
  have h := integral_abs_cos (0-z.arg)
  rw [show π-z.arg=0-z.arg+π by ring,h,mul_comm]
end RectangleDirections
namespace RectangleMagnitude
open FirstMagnitude RectangleDirections MeasureTheory Set Real Finset
variable {ι : Type*} [Fintype ι]
theorem line_moment {H : ℝ} (pos : 0<H) (small : H^3≤3) (w x : ι→ℝ)
    (inside : ∀ i,x i∈Set.Icc (-H) H) :
    energy (fun i j => |x i-x j|) w + ((∑ i,w i*(x i)^2)-(∑ i,w i)*H^2)^2/4 ≤ H*(∑ i,w i)^2 := by
  let μ := interval (-H) H
  let m := ∑ i,w i
  let f (s : ℝ) := cumulative w x s-m/2
  let q := ∑ i,w i*(x i)^2
  let I := (m*H^2-q)/2
  have h1 : Integrable (cumulative w x) μ := cumulative_integrable .. 
  have hf : Integrable f μ := h1.sub (integrable_const _)
  have h2 : Integrable (fun s => (f s)^2) μ := by
    have v := ((cumulative_sq_integrable (-H) H w x).sub (h1.const_mul m)).add (integrable_const ((m/2)^2))
    exact v.congr (.of_forall fun s => by dsimp [f]; ring)
  have idb : ∀ᵐ s ∂μ, ‖s‖≤H := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= -H) (b:=H))] with s hs
    exact abs_le.mpr ⟨hs.1.le,hs.2⟩
  have hsf : Integrable (fun s => s*f s) μ := hf.bdd_mul measurable_id.aestronglyMeasurable idb
  have s1 : Integrable (fun s : ℝ => s) μ := (integrable_const H).mono' measurable_id.aestronglyMeasurable idb
  have s2 : Integrable (fun s : ℝ => s^2) μ := by simpa [pow_two] using s1.bdd_mul measurable_id.aestronglyMeasurable idb
  have hab : -H≤H := by linarith
  have inner : (∫ s,s*f s ∂μ)=I := by
    have term (i : ι) : Integrable (fun s => w i*(s*cut (x i) s)) μ :=
      ((cut_integrable (-H) H (x i)).bdd_mul measurable_id.aestronglyMeasurable idb).const_mul _
    have id (s : ℝ) : s*f s=(∑ i,w i*(s*cut (x i) s))-(m/2)*s := by
      dsimp [f,cumulative];rw [mul_sub,Finset.mul_sum];congr 1 <;> first | ring | apply Finset.sum_congr rfl;intros;ring
    simp_rw [id]
    rw [integral_sub (integrable_finsetSum _ fun i _ => term i) (s1.const_mul _),integral_finsetSum _ fun i _ => term i, integral_const_mul]
    dsimp only [μ]
    simp_rw [integral_const_mul,weighted_cut_interval (inside _),interval_identity hab]
    dsimp [I,m,q]
    simp_rw [mul_div_assoc',mul_sub]
    rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_mul]; ring
  have square : (∫ s,s^2 ∂μ)=2*H^3/3 := by
    dsimp [μ,interval]; rw [←intervalIntegral.integral_of_le hab,integral_pow]; norm_num; ring
  have subInt : Integrable (fun s => (f s)^2-I*(s*f s)) μ := h2.sub (hsf.const_mul I)
  have nn := integral_nonneg (μ:=μ) fun s => sq_nonneg (f s-I/2*s)
  have expand (s : ℝ) : (f s-I/2*s)^2=(f s)^2-I*(s*f s)+(I^2/4)*(s^2) := by ring
  simp_rw [expand] at nn
  rw [integral_add subInt (s2.const_mul (I^2/4)),integral_sub h2 (hsf.const_mul _),
    integral_const_mul,integral_const_mul,inner,square] at nn
  have loss := line_exact_deficit hab w x inside
  change _=2*∫ s,(f s)^2 ∂μ at loss
  change _+(q-m*H^2)^2/4≤H*m^2
  have c := mul_le_mul_of_nonneg_left small (sq_nonneg I)
  have algebra : (q-m*H^2)^2=4*I^2 := by dsimp [I];ring
  change (H- -H)/2*m^2-_=_ at loss
  nlinarith only [c,algebra,loss,nn]
open FirstMagnitude RectangleDirections Real Finset Set MeasureTheory
open scoped Real
abbrev quadrant := Real.pi/2
def rect (a b : ℝ) := {z : ℂ | |z.re|≤a ∧ |z.im|≤b}
def H (s : ℝ) := cos s+sin s
def projEnergy {n : ℕ} (x : Fin n→ℂ) (w : Fin n→ℝ) (s : ℝ) :=
  energy (fun i j => |proj s (x i)-proj s (x j)|) w
def second {n : ℕ} (x : Fin n→ℂ) (w : Fin n→ℝ) (s : ℝ) := ∑ i,w i*(proj s (x i))^2
def radialMoment {n : ℕ} (x : Fin n→ℂ) (w : Fin n→ℝ) := (∑ i,w i*((x i).re^2+(x i).im^2))/2
theorem second_pair {n : ℕ} (x : Fin n→ℂ) (w : Fin n→ℝ) (s : ℝ) :
    second x w s+second x w (s+quadrant)=2*radialMoment x w := by
  simp only [second,radialMoment,←sum_add_distrib,cos_add_pi_div_two,sin_add_pi_div_two,proj]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  apply sum_congr rfl;intro i _
  rw [←mul_add]
  congr 1
  nlinarith only [congrArg (fun a : ℝ => ((x i).re^2+(x i).im^2)*a) (sin_sq_add_cos_sq s)]
theorem quadrant_bounds {s : ℝ} (hs : s∈Set.Icc 0 quadrant) :
    0≤cos s ∧ 0≤sin s ∧ 0<H s ∧ (H s)^3≤3 := by
  have c := cos_nonneg_of_mem_Icc (show s∈Set.Icc (-(π/2)) (π/2) from ⟨by linarith [hs.1,pi_pos],hs.2⟩)
  have d := sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans (by dsimp [quadrant];linarith [pi_pos]))
  have eq := sin_sq_add_cos_sq s
  have pos : 0<cos s+sin s := by
    by_contra! bad
    have hc : cos s=0 := by linarith
    have hd : sin s=0 := by linarith
    rw [hc,hd] at eq
    norm_num at eq
  have sq : (cos s+sin s)^2≤2 := by nlinarith [sq_nonneg (cos s-sin s)]
  have le : cos s+sin s≤3/2 := by nlinarith [sq_nonneg (cos s+sin s-3/2)]
  refine ⟨c,d,pos,?_⟩; unfold H
  nlinarith only [mul_le_mul_of_nonneg_right sq pos.le,le]
theorem quadrant_support {s : ℝ} (hs : s∈Set.Icc 0 quadrant) {z : ℂ} (hz : z∈rect 1 1) :
    proj s z∈Set.Icc (-H s) (H s) ∧ proj (s+quadrant) z∈Set.Icc (-H s) (H s) := by
  obtain ⟨c,d,_,_⟩ := quadrant_bounds hs
  obtain ⟨xr,xi⟩ := hz
  have first := mul_le_mul_of_nonneg_right xr c
  have next := mul_le_mul_of_nonneg_right xi d
  have last := mul_le_mul_of_nonneg_right xi c
  have alt := mul_le_mul_of_nonneg_right xr d
  have v := abs_add_le (z.re*cos s) (z.im*sin s)
  have v' := abs_add_le (z.re*(-sin s)) (z.im*cos s)
  simp only [abs_mul,abs_neg,abs_of_nonneg c,abs_of_nonneg d] at v v'
  constructor
  · exact abs_le.mp (by unfold proj H; linarith)
  · apply abs_le.mp; simp only [proj,cos_add_pi_div_two,sin_add_pi_div_two,H]; linarith
theorem sector_bound {n : ℕ} (x : Fin n→ℂ) (w : Fin n→ℝ) (hx : ∀ i,x i∈rect 1 1)
    {s : ℝ} (hs : s∈Set.Icc 0 quadrant) :
    projEnergy x w s+projEnergy x w (s+quadrant) ≤
    2*(H s*(∑ i,w i)^2) - ((∑ i,w i)*(H s)^2-radialMoment x w)^2/2 := by
  obtain ⟨_,_,hp,hl⟩ := quadrant_bounds hs
  have a := line_moment hp hl w (fun i => proj s (x i)) (fun i => (quadrant_support hs (hx i)).1)
  have b := line_moment hp hl w (fun i => proj (s+quadrant) (x i)) (fun i => (quadrant_support hs (hx i)).2)
  change projEnergy x w s+(second x w s-_*_)^2/4≤_ at a
  change projEnergy x w (s+quadrant)+(second x w (s+quadrant)-_*_)^2/4≤_ at b
  rw [show radialMoment x w=(second x w s+second x w (s+quadrant))/2 by linarith only [second_pair x w s]]
  nlinarith only [a,b,sq_nonneg (second x w s-second x w (s+quadrant))]
theorem variance (m c : ℝ) :
    m^2/12≤∫ s in (0:ℝ)..quadrant,(m*(H s)^2-c)^2 := by
  let b := m-c
  have eq (s : ℝ) : (m*(H s)^2-c)^2=b^2+(4*b*m)*(sin s*cos s)+(4*m^2)*(sin s^2*cos s^2) := by
    have hs : (H s)^2=1+2*sin s*cos s := by unfold H;nlinarith only [cos_sq_add_sin_sq s]
    rw [hs]; dsimp [b]; ring
  simp_rw [eq]
  have h1 : Continuous (fun s : ℝ => b^2+(4*b*m)*(sin s*cos s)) := by fun_prop
  have h2 : Continuous (fun s : ℝ => (4*m^2)*(sin s^2*cos s^2)) := by fun_prop
  have h3 : Continuous (fun s : ℝ => (4*b*m)*(sin s*cos s)) := by fun_prop
  rw [intervalIntegral.integral_add (h1.intervalIntegrable ..) (h2.intervalIntegrable ..),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable ..) (h3.intervalIntegrable ..),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_mul_cos₁,integral_sin_sq_mul_cos_sq]
  simp only [quadrant,sub_zero,sin_zero,sin_pi_div_two,zero_pow,one_pow,mul_zero,neg_zero,smul_eq_mul,
    show 4*(π/2)=2*π by ring,Real.sin_two_pi]
  nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg b),
    mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg m),sq_nonneg (3*b+2*m)]
theorem paired_integral {n : ℕ} (x : Fin n→ℂ) (w : Fin n→ℝ) :
    (∫ s in (0:ℝ)..quadrant,projEnergy x w s+projEnergy x w (s+quadrant)) =
      2*energy (fun i j => dist (x i) (x j)) w := by
  have cp : Continuous (projEnergy x w) := by unfold projEnergy energy proj;fun_prop
  have cq : Continuous (fun s : ℝ => projEnergy x w (s+quadrant)) := cp.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (cp.intervalIntegrable ..) (cq.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right]
  simp only [zero_add,show quadrant+quadrant=π by unfold quadrant;ring]
  rw [intervalIntegral.integral_add_adjacent_intervals (cp.intervalIntegrable ..) (cp.intervalIntegrable ..)]
  have row (i : Fin n) : Continuous (fun s => ∑ j,w i*w j*|proj s (x i)-proj s (x j)|) := by unfold proj;fun_prop
  unfold projEnergy energy
  rw [intervalIntegral.integral_finsetSum (fun i _ => (row i).intervalIntegrable ..),Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (show Continuous (fun s => w i*w j*|proj s (x i)-proj s (x j)|) by unfold proj;fun_prop).intervalIntegrable ..),Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [intervalIntegral.integral_const_mul]
  simp_rw [←proj_sub]
  rw [absolute_average,dist_eq_norm];ring
theorem square_energy : energyBound (rect 1 1) (95/48) := by
  intro n x w hx
  let m := ∑ i,w i
  let c := radialMoment x w
  have first : Continuous (fun s=>projEnergy x w s+projEnergy x w (s+quadrant)) := by unfold projEnergy energy proj;fun_prop
  have a : Continuous (fun s=>2*(H s*m^2)) := by unfold H;fun_prop
  have b : Continuous (fun s=>(m*(H s)^2-c)^2/2) := by unfold H;fun_prop
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=quadrant) (by unfold quadrant;positivity)
    (first.intervalIntegrable ..) ((a.sub b).intervalIntegrable ..) (fun s hs => sector_bound x w hx hs)
  change (∫ s in (0:ℝ)..quadrant,projEnergy x w s+projEnergy x w (s+quadrant)) ≤ ∫ s in (0:ℝ)..quadrant,
    2*(H s*m^2)-(m*(H s)^2-c)^2/2 at cmp
  have wh : (∫ s in (0:ℝ)..quadrant,H s)=2 := by
    unfold H;rw [intervalIntegral.integral_add (continuous_cos.intervalIntegrable ..) (continuous_sin.intervalIntegrable ..)]
    norm_num [integral_sin,integral_cos,quadrant]
  rw [paired_integral,intervalIntegral.integral_sub (a.intervalIntegrable ..) (b.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,intervalIntegral.integral_div,wh] at cmp
  change _≤95/48*m^2
  linarith only [cmp,variance m c]
abbrev Mixture := List (ℝ×ℝ)
def mass (w : Mixture) := (w.map Prod.fst).sum
def mix (w : Mixture) (r : ℝ) := (w.map (fun t => t.1*(1+max r t.2))).sum
def supported (w : Mixture) (u : ℝ) := ∀ t∈w, 0≤t.1 ∧ t.2∈Set.Icc 0 u
theorem mix_right {w : Mixture} {a u : ℝ} (supported : supported w u) (h : u≤a) :
    mix w a=mass w*(1+a) := by
  induction w with
  | nil => simp [mix,mass]
  | cons t l ih =>
    have ht := supported t (List.mem_cons_self ..)
    have hl := ih (fun v hv => supported v (List.mem_cons_of_mem _ hv))
    simpa [mix,mass,max_eq_left (ht.2.2.trans h),add_mul] using congrArg (fun z : ℝ => t.1*(1+a)+z) hl
theorem finite_mix {f : ℝ→ℝ} (conv : ConvexOn ℝ (Set.Icc 0 1) f) (mono : MonotoneOn f (Set.Icc 0 1))
    (T : Finset ℝ) {u L : ℝ} (hu : u∈Set.Icc 0 1) (hL : 0≤L)
    (domain : ∀ x∈T, x∈Set.Ico 0 u)
    (slopeBound : ∀ x∈T, (f u-f x)/(u-x)≤L) :
    ∃ w : Mixture, supported w u ∧ mass w=L ∧
      ∀ x∈insert u T, f x=f u-L*(1+u)+mix w x := by
  classical
  induction T using Finset.induction_on_max generalizing u L with
  | empty =>
    refine ⟨[(L,0)],?_,by simp [mass],?_⟩
    · rintro t ht
      simp only [List.mem_singleton] at ht
      subst t
      exact ⟨hL,le_rfl,hu.1⟩
    · intro x hx
      simp at hx
      subst x
      simp [mix,max_eq_left hu.1]
  | insert v T order ih =>
    have hv := domain v (mem_insert_self ..)
    have hv' : v∈Set.Icc 0 1 := ⟨hv.1,hv.2.le.trans hu.2⟩
    let k := (f u-f v)/(u-v)
    have hk : 0≤k := div_nonneg (sub_nonneg.mpr (mono hv' hu hv.2.le)) (sub_nonneg.mpr hv.2.le)
    have hk' : k≤L := slopeBound v (mem_insert_self ..)
    have equation : f u-f v=k*(u-v) := by dsimp [k];field_simp [ne_of_gt (sub_pos.mpr hv.2)]
    obtain ⟨w,hw,hm,values⟩ := ih hv' hk (fun x hx => ⟨(domain x (mem_insert_of_mem hx)).1,order x hx⟩)
      (fun x hx => conv.slope_mono_adjacent ⟨(domain x (mem_insert_of_mem hx)).1,(order x hx).le.trans hv'.2⟩ hu (order x hx) hv.2)
    let z : Mixture := (L-k,u)::w
    have hz : supported z u := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨sub_nonneg.mpr hk',hu.1,le_rfl⟩
      · exact ⟨(hw t ht).1,(hw t ht).2.1,(hw t ht).2.2.trans hv.2.le⟩
    have hmass : mass z=L := by
      change L-k+mass w=L
      rw [hm];ring
    refine ⟨z,hz,hmass,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rw [mix_right hz le_rfl,hmass];ring
    · have hxv : x≤u := (domain x hx).2.le
      have val := values x hx
      change _=_+((L-k)*(1+max x u)+mix w x)
      rw [max_eq_right hxv]
      linarith only [equation,val]
open FirstMagnitude Finset MeasureTheory
def oneCut (r x y : ℝ) := max |x| (r*|y|)
def symCut (r : ℝ) (z : ℂ) := oneCut r z.re z.im + oneCut r z.im z.re
def kernelMix (w : Mixture) (z : ℂ) := (w.map (fun t => t.1*symCut t.2 z)).sum
theorem cut_abs {r : ℝ} (hr : 0≤r) (x y : ℝ) : oneCut r x y = (|x+r*y|+|x-r*y|)/2 := by
  unfold oneCut
  rw [show r*|y|=|r*y| by rw [abs_mul,abs_of_nonneg hr]]
  generalize r*y=z
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith
theorem energy_linear {n : ℕ} (w : Fin n→ℝ) (A B : Fin n→Fin n→ℝ) (s t : ℝ) :
    energy (fun i j=>s*A i j+t*B i j) w=s*energy A w+t*energy B w := by
  simp only [energy,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intros <;> ring
theorem linear_form_bound {n : ℕ} (w x y : Fin n→ℝ) {r : ℝ}
    (hx : ∀ i,|x i|≤1) (hy : ∀ i,|y i|≤1) :
    energy (fun i j=>|(x i+r*y i)-(x j+r*y j)|) w≤(1+|r|)*(∑i,w i)^2 := by
  let u:=1+|r|
  have su (i) : x i+r*y i ∈ Set.Icc (-u) u := by
    apply abs_le.mp
    calc
      _ ≤ |x i|+|r*y i| := abs_add_le .. 
      _ ≤ _ := by rw [abs_mul];dsimp [u];linarith only [hx i,mul_le_mul_of_nonneg_left (hy i) (abs_nonneg r)]
  have e:=line_exact_deficit (show -u≤u by dsimp [u];linarith [abs_nonneg r]) w _ su
  have h:=integral_nonneg (μ:=interval (-u) u) (fun s => sq_nonneg (cumulative w (fun i=>x i+r*y i) s-(∑ i,w i)/2))
  change _≤u*(∑ i,w i)^2
  linarith only [e,h]
theorem one_cut_bound {n : ℕ} (w x y : Fin n→ℝ) {r : ℝ} (hr : 0≤r)
    (hx : ∀ i,|x i|≤1) (hy : ∀ i,|y i|≤1) :
    energy (fun i j=>oneCut r (x i-x j) (y i-y j)) w≤(1+r)*(∑i,w i)^2 := by
  have eq (i j : Fin n) : oneCut r (x i-x j) (y i-y j)=
    (1/2:ℝ)*|(x i+r*y i)-(x j+r*y j)|+(1/2:ℝ)*|(x i+(-r)*y i)-(x j+(-r)*y j)| := by
    rw [cut_abs hr,show x i-x j+r*(y i-y j)=(x i+r*y i)-(x j+r*y j) by ring,
      show x i-x j-r*(y i-y j)=(x i+(-r)*y i)-(x j+(-r)*y j) by ring];ring
  simp_rw [eq]
  rw [energy_linear]
  have a := linear_form_bound w x y (r:=r) hx hy
  have b := linear_form_bound w x y (r:=-r) hx hy
  simp only [abs_neg,abs_of_nonneg hr] at a b
  linarith
theorem sym_cut_bound {n : ℕ} (w : Fin n→ℝ) (p : Fin n→ℂ) {r : ℝ} (hr : 0≤r)
    (hp : ∀ i,p i∈rect 1 1) :
    energy (fun i j=>symCut r (p i-p j)) w≤2*(1+r)*(∑i,w i)^2 := by
  let x:=fun i=>(p i).re
  let y:=fun i=>(p i).im
  let a:=fun i j => oneCut r (x i-x j) (y i-y j)
  let b:=fun i j => oneCut r (y i-y j) (x i-x j)
  change energy (fun i j => a i j+b i j) w≤_
  have e:=energy_linear w a b 1 1
  simp only [one_mul] at e
  have h1:=one_cut_bound w x y hr (fun i=>(hp i).1) (fun i=>(hp i).2)
  have h2:=one_cut_bound w y x hr (fun i=>(hp i).2) (fun i=>(hp i).1)
  change energy a w≤_ at h1
  change energy b w≤_ at h2
  linarith only [e,h1,h2]
theorem mixture_bound {n : ℕ} (w : Fin n→ℝ) (p : Fin n→ℂ) (hp : ∀ i,p i∈rect 1 1)
    {c : Mixture} (hc : supported c 1) :
    energy (fun i j=>kernelMix c (p i-p j)) w≤2*mix c 0*(∑i,w i)^2 := by
  induction c with
  | nil => simp [kernelMix,mix,energy]
  | cons t l ih =>
    have ht:=hc t (List.mem_cons_self ..)
    have h:=ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    have e:=energy_linear w (fun i j=>symCut t.2 (p i-p j)) (fun i j=>kernelMix l (p i-p j)) t.1 1
    simp only [one_mul] at e
    have h' := mul_le_mul_of_nonneg_left (sym_cut_bound w p ht.2.1 hp) ht.1
    change energy _ _≤2*(t.1*(1+max 0 t.2)+mix l 0)*(∑i,w i)^2
    rw [max_eq_right ht.2.1]
    change energy (fun i j=>t.1*symCut t.2 (p i-p j)+kernelMix l (p i-p j)) w≤_
    rw [e];linarith only [h,h']
open Set Real
def profile (p r : ℝ) := (1+r^p)^(1/p)
def gradient (p r : ℝ) := r^(p-1)*(1+r^p)^(1/p-1)
def curvature (p r : ℝ) := (p-1)*r^(p-2)*(1+r^p)^(1/p-2)
def coefficient (p : ℝ) := (p-1)/4
def residual (p r : ℝ) := profile p r-coefficient p*profile 2 r
theorem profile_deriv {p r : ℝ} (hp : 1<p) (hr : 0≤r) : HasDerivAt (profile p) (gradient p r) r := by
  have hpos : 0<1+r^p := by positivity
  have h := ((Real.hasDerivAt_rpow_const (x:=r) (p:=p) (Or.inr hp.le)).const_add 1).rpow_const (p:=1/p) (Or.inl hpos.ne')
  convert h using 1 <;> try rfl
  unfold gradient
  field_simp [show p≠0 by linarith]
theorem gradient_deriv {p r : ℝ} (hp : 1<p) (hr : 0<r) : HasDerivAt (gradient p) (curvature p r) r := by
  let A:=1+r^p
  have apos : 0<A := by dsimp [A];positivity
  have hp0 : p≠0 := by linarith
  have h₁ := Real.hasDerivAt_rpow_const (x:=r) (p:=p-1) (Or.inl hr.ne')
  have h₂ := ((Real.hasDerivAt_rpow_const (x:=r) (p:=p) (Or.inl hr.ne')).const_add 1).rpow_const (p:=1/p-1) (Or.inl apos.ne')
  convert h₁.mul h₂ using 1 <;> try rfl
  change curvature p r = (p-1)*r^(p-1-1)*A^(1/p-1)+r^(p-1)*(p*r^(p-1)*(1/p-1)*A^(1/p-1-1))
  have pows : r^(p-1)*r^(p-1) = r^(p-2)*r^p := by
    rw [←Real.rpow_add hr,←Real.rpow_add hr];congr 1;ring
  have base : A^(1/p-1)=A^(1/p-2)*A := by
    rw [←Real.rpow_add_one apos.ne'];congr 1;ring
  rw [base,show p-1-1=p-2 by ring,show 1/p-1-1=1/p-2 by ring]
  unfold curvature
  change (p-1)*r^(p-2)*A^(1/p-2)=_
  have coef : p*(1/p-1)=1-p := by field_simp [hp0]
  rw [show r^(p-1)*(p*r^(p-1)*(1/p-1)*A^(1/p-2))=(1-p)*(r^(p-1)*r^(p-1))*A^(1/p-2) by rw [←coef];ring,pows]
  dsimp only [A];ring
theorem curvature_gap {p r : ℝ} (hp : 1<p) (hp' : p≤2) (hr : r∈Set.Ioo 0 1) :
    0≤curvature p r-coefficient p*curvature 2 r := by
  have rp := Real.rpow_nonneg hr.1.le p
  have ru := Real.rpow_le_one hr.1.le hr.2.le (by linarith : 0≤p)
  have lowerRad := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (by linarith : p-2≤0)
  have ap : 0<1+r^p := by positivity
  have ae := Real.rpow_le_rpow_of_exponent_le (x:=1+r^p) (by linarith) (show (-2:ℝ)≤1/p-2 by linarith [show 0≤1/p by positivity])
  have lb : (1/4:ℝ)≤(1+r^p)^(-2:ℝ) := by
    rw [Real.rpow_neg ap.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_self_le_mul_self ap.le (show 1+r^p≤2 by linarith)]
  have a := (lb.trans ae)
  have lead : (p-1)/4≤curvature p r := by
    unfold curvature
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul lowerRad a (by norm_num) (Real.rpow_nonneg hr.1.le _)) (sub_nonneg.mpr hp.le)]
  have upper : curvature 2 r≤1 := by
    simp only [curvature,show (2:ℝ)-2=0 by norm_num,Real.rpow_zero,mul_one,show (2:ℝ)-1=1 by norm_num,one_mul]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.rpow_nonneg hr.1.le (2:ℝ)]) (by norm_num)
  unfold coefficient
  nlinarith only [lead,mul_le_mul_of_nonneg_left upper (show 0≤(p-1)/4 by linarith)]
theorem residual_convex {p : ℝ} (hp : 1<p) (hp' : p≤2) : ConvexOn ℝ (Set.Icc 0 1) (residual p) := by
  have d {r} (hr : 0≤r) := (profile_deriv hp hr).sub ((profile_deriv (by norm_num : (1:ℝ)<2) hr).const_mul (coefficient p))
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=fun r => gradient p r-coefficient p*gradient 2 r)
    (f'':=fun r => curvature p r-coefficient p*curvature 2 r) (convex_Icc ..)
  · intro r hr;exact (d hr.1).continuousAt.continuousWithinAt
  · rw [interior_Icc];intro r hr;exact (d hr.1.le).hasDerivWithinAt
  · rw [interior_Icc];intro r hr
    exact ((gradient_deriv hp hr.1).sub ((gradient_deriv (by norm_num : (1:ℝ)<2) hr.1).const_mul (coefficient p))).hasDerivWithinAt
  · rw [interior_Icc];exact fun r hr => curvature_gap hp hp' hr
theorem profile_endpoint {p : ℝ} : gradient p 1=profile p 1/2 := by
  simp [gradient,profile,Real.rpow_sub_one (by norm_num : (2:ℝ)≠0),one_add_one_eq_two]
theorem residual_endpoints {p : ℝ} (hp : 1<p) :
    HasDerivAt (residual p) 0 0 ∧ HasDerivAt (residual p) (residual p 1/2) 1 := by
  have d {r} (hr : 0≤r) := (profile_deriv hp hr).sub ((profile_deriv (by norm_num : (1:ℝ)<2) hr).const_mul (coefficient p))
  constructor
  · have h0 := d (r:=0) le_rfl
    change HasDerivAt (residual p) _ _ at h0
    simpa [gradient,Real.zero_rpow (by linarith : p-1≠0),show (2:ℝ)-1=1 by norm_num] using h0
  · convert d (r:=1) (by norm_num) using 1 <;> try rfl
    rw [profile_endpoint,profile_endpoint];unfold residual;ring
theorem residual_mono {p : ℝ} (hp : 1<p) (hp' : p≤2) : MonotoneOn (residual p) (Set.Icc 0 1) := by
  let f:=residual p
  have cv:=residual_convex hp hp'
  have nonneg {x:ℝ} (hx : x∈Set.Icc 0 1) (pos : 0<x) : 0≤(f x-f 0)/(x-0) := by
    simpa [slope_def_field] using cv.le_slope_of_hasDerivAt (by simp) hx pos (residual_endpoints hp).1
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hxy
  · rfl
  have h : 0≤(f y-f x)/(y-x) := by
    rcases hx.1.eq_or_lt with h|h
    · subst x;exact nonneg hy hxy
    · exact (nonneg hx h).trans (cv.slope_mono_adjacent (by simp) hy h hxy)
  exact sub_nonneg.mp (by simpa only [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hxy))] using (mul_nonneg h (sub_pos.mpr hxy).le))
def lpNorm (p : ℝ) (z : ℂ) := (|z.re|^p+|z.im|^p)^(1/p)
def largest (z : ℂ) := max |z.re| |z.im|
def smallest (z : ℂ) := min |z.re| |z.im|
def aspect (z : ℂ) := smallest z/largest z
theorem aspect_bounds (z : ℂ) : aspect z∈Set.Icc 0 1 := by
  have hL : 0≤largest z := (abs_nonneg _).trans (le_max_left ..)
  have hs : 0≤smallest z := le_min (abs_nonneg _) (abs_nonneg _)
  have hl : smallest z≤largest z := (min_le_left ..).trans (le_max_left ..)
  refine ⟨div_nonneg hs hL,?_⟩
  rcases hL.eq_or_lt with h|h
  · simp [aspect,h.symm]
  · exact (div_le_one h).mpr hl
theorem lp_factor {p : ℝ} (hp : 0<p) (z : ℂ) : lpNorm p z=largest z*profile p (aspect z) := by
  let a:=largest z
  let b:=smallest z
  have ha : 0≤a := (abs_nonneg _).trans (le_max_left ..)
  have hb : 0≤b := le_min (abs_nonneg _) (abs_nonneg _)
  have hba : b≤a := (min_le_left ..).trans (le_max_left ..)
  have ab : |z.re|^p+|z.im|^p=a^p+b^p := by
    rcases le_total |z.re| |z.im| with h|h <;> simp [a,b,largest,smallest,max_eq_right h,max_eq_left h,min_eq_left h,min_eq_right h,add_comm]
  change (|z.re|^p+|z.im|^p)^(1/p)=a*(1+(b/a)^p)^(1/p)
  rw [ab]
  rcases ha.eq_or_lt with h|h
  · have b0 : b=0 := by linarith
    simp [←h,b0,Real.zero_rpow hp.ne',Real.zero_rpow (inv_ne_zero hp.ne')]
  · have powpos:=Real.rpow_pos_of_pos h p
    rw [show a^p+b^p=a^p*(1+(b/a)^p) by rw [Real.div_rpow hb ha];field_simp [powpos.ne']]
    rw [Real.mul_rpow powpos.le (by positivity),←Real.rpow_mul ha]
    simp [hp.ne']
theorem lp_two (z : ℂ) : lpNorm 2 z=‖z‖ := by
  rw [lpNorm,Complex.norm_eq_sqrt_sq_add_sq,Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]
theorem cut_factor {t : ℝ} (ht : t∈Set.Icc 0 1) (z : ℂ) :
    symCut t z=largest z*(1+max (aspect z) t) := by
  have aux (a b : ℝ) (hb : 0≤b) (hba : b≤a) : max a (t*b)+max b (t*a)=a*(1+max (b/a) t) := by
    have ha:=hb.trans hba
    rw [max_eq_left (show t*b≤a by linarith only [hba,mul_le_mul_of_nonneg_right ht.2 hb]),
      mul_add,mul_one,mul_max_of_nonneg _ _ ha]
    rcases ha.eq_or_lt with h|h
    · have b0 : b=0 := by linarith
      simp [←h,b0]
    · rw [mul_div_cancel₀ _ h.ne',mul_comm a t]
  rcases le_total |z.re| |z.im| with h|h
  · simpa [symCut,oneCut,largest,smallest,aspect,max_eq_right h,min_eq_left h,add_comm] using aux _ _ (abs_nonneg _) h
  · simpa [symCut,oneCut,largest,smallest,aspect,max_eq_left h,min_eq_right h] using aux _ _ (abs_nonneg _) h
theorem kernel_factor {c : Mixture} (hc : supported c 1) (z : ℂ) :
    kernelMix c z=largest z*mix c (aspect z) := by
  induction c with
  | nil => simp [kernelMix,mix]
  | cons t l ih =>
    have ht:=hc t (List.mem_cons_self ..)
    have hl:=ih (fun v hv=>hc v (List.mem_cons_of_mem _ hv))
    change t.1*symCut t.2 z+kernelMix l z=largest z*(t.1*(1+max (aspect z) t.2)+mix l (aspect z))
    rw [hl,cut_factor ht.2];ring
theorem lp_gap {p : ℝ} (hp : 1<p) (hp' : p≤2) {n : ℕ} (z : Fin n→ℂ) (w : Fin n→ℝ)
    (hz : ∀ i,z i∈rect 1 1) :
    energy (fun i j=>lpNorm p (z i-z j)) w≤(2-coefficient p/48)*(∑i,w i)^2 := by
  classical
  let T : Finset ℝ := insert 0 (univ.image fun q : Fin n×Fin n => aspect (z q.1-z q.2))
  have hT (x) (h : x∈T) : x∈Set.Icc 0 1 := by
    rcases mem_insert.mp h with rfl|hx
    · exact ⟨le_rfl,zero_le_one⟩
    · rcases mem_image.mp hx with ⟨q,_,rfl⟩;exact aspect_bounds _
  let f:=residual p
  have cv:=residual_convex hp hp'
  have mo:=residual_mono hp hp'
  have e1:= (residual_endpoints hp).2
  have fzero : f 0=1-coefficient p := by
    simp [f,residual,profile,Real.zero_rpow (by linarith : p≠0)]
  have fpos : 0≤f 1/2 := by
    have low:=mo (show 0∈Set.Icc (0:ℝ) 1 by simp) (show 1∈Set.Icc (0:ℝ) 1 by simp) zero_le_one
    change f 0≤f 1 at low;rw [fzero] at low;dsimp [coefficient] at low;linarith
  have domain (x : ℝ) (hx : x∈T.erase 1) : x∈Set.Ico 0 1 :=
    ⟨(hT _ (mem_of_mem_erase hx)).1,lt_of_le_of_ne (hT _ (mem_of_mem_erase hx)).2 (ne_of_mem_erase hx)⟩
  have sec (x : ℝ) (hx : x∈T.erase 1) : (f 1-f x)/(1-x)≤f 1/2 := by
    have v:=cv.slope_le_of_hasDerivAt (hT _ (mem_of_mem_erase hx)) (by simp) (domain x hx).2 e1
    simpa only [slope_def_field] using v
  obtain ⟨c,hc,hm,hvals⟩:=finite_mix cv mo (T.erase 1) (u:=1) (L:=f 1/2) (by simp) fpos domain sec
  have val {x} (hx : x∈T) : f x=mix c x := by
    have inT : x∈insert 1 (T.erase 1) := by
      by_cases h:x=1
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨h,hx⟩)
    have v:=hvals x inT
    change f x=f 1-f 1/2*(1+1)+mix c x at v
    linarith only [v]
  have matchD (i j) : lpNorm p (z i-z j)=coefficient p*dist (z i) (z j)+kernelMix c (z i-z j) := by
    let y:=z i-z j
    have hr : aspect y∈T := mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
    have q:=val hr
    change profile p (aspect y)-coefficient p*profile 2 (aspect y)=_ at q
    rw [dist_eq_norm,←lp_two,lp_factor (by norm_num : (0:ℝ)<2),lp_factor (by linarith : 0<p),kernel_factor hc]
    change largest y*profile p (aspect y)=coefficient p*(largest y*profile 2 (aspect y))+largest y*mix c (aspect y)
    linear_combination largest y*q
  have hmix:=mixture_bound w z hz hc
  rw [←val (mem_insert_self ..),fzero] at hmix
  have eu:=mul_le_mul_of_nonneg_left (square_energy n z w hz) (show 0≤coefficient p by dsimp [coefficient];linarith)
  have eq:=energy_linear w (fun i j=>dist (z i) (z j)) (fun i j=>kernelMix c (z i-z j)) (coefficient p) 1
  simp only [one_mul] at eq
  simp_rw [matchD]
  linarith only [eq,eu,hmix]
end RectangleMagnitude
namespace RectangleMagnitude
open FirstMagnitude Real Finset Set
variable {X : Type*} [PseudoMetricSpace X]
def positiveRatios (S : Set X) (t : ℝ) : Set ℝ := {r | r=0 ∨ ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ (∀ i,0≤a i) ∧ ∑ i,a i=1 ∧ 0<energy (fun i j => exp (-(t*dist (p i) (p j)))) a ∧
  r=(energy (fun i j => exp (-(t*dist (p i) (p j)))) a)⁻¹}
def maximumDiversity (S : Set X) (t : ℝ) := sSup (positiveRatios S t)
theorem bounded_ratios {S : Set X} {C t : ℝ} (hC : energyBound S C) (ht : 0≤t) : BddAbove (ratios S t) := by
  refine ⟨exp (t*C),?_⟩
  rintro r (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
  · exact (exp_pos _).le
  · have hi := exponential_bound hC ht p a hp
    rw [hm,one_pow] at hi
    rwa [inv_eq_one_div, div_le_iff₀ he]
theorem positive_subset (S : Set X) (t : ℝ) : positiveRatios S t⊆ratios S t := by
  rintro r (rfl|⟨n,p,a,hp,_,hm,he,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨n,p,a,hp,hm,he,rfl⟩
theorem diversity_le {S : Set X} {C t : ℝ} (hc : energyBound S C) (ht : 0≤t) :
    maximumDiversity S t≤magnitude S t :=
  csSup_le_csSup (bounded_ratios hc ht) ⟨0,Or.inl rfl⟩ (positive_subset S t)
def midpoints (A B : Set ℂ) := {z | ∃ a∈A, ∃ b∈B, z=(1+1:ℝ)⁻¹ • (a+b)}
theorem midpoint_rect {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=2) :
    midpoints (rect a b) (rect b a)=rect 1 1 := by
  ext z
  norm_num only [show (1+1:ℝ)=2 by norm_num,midpoints,Set.mem_setOf_eq]
  constructor
  · rintro ⟨p,⟨pr,pi⟩,q,⟨qr,qi⟩,rfl⟩
    constructor <;> simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.add_re,Complex.add_im,zero_mul,sub_zero,add_zero,abs_mul,abs_inv,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    · linarith [abs_add_le p.re q.re]
    · linarith [abs_add_le p.im q.im]
  · rintro ⟨zr,zi⟩
    refine ⟨⟨a*z.re,b*z.im⟩,⟨?_,?_⟩,⟨b*z.re,a*z.im⟩,⟨?_,?_⟩,?_⟩
    all_goals try (simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb];first | nlinarith only [mul_le_mul_of_nonneg_left zr ha] | nlinarith only [mul_le_mul_of_nonneg_left zi hb] | nlinarith only [mul_le_mul_of_nonneg_left zr hb] | nlinarith only [mul_le_mul_of_nonneg_left zi ha])
    apply Complex.ext <;> simp [Complex.real_smul] <;> nlinarith only [congrArg (fun k : ℝ => k*z.re) hab,congrArg (fun k : ℝ => k*z.im) hab]
theorem expanded_energy {a b : ℝ} (ha : a≤2) (hb : b≤2) : energyBound (rect a b) (2*(95/48)) := by
  intro n p w hp
  let q := fun i => (1/2:ℝ) • p i
  have hq (i) : q i∈rect 1 1 := by
    obtain ⟨pr,pi⟩ := hp i
    constructor <;> simp [q,Complex.real_smul,abs_mul] <;> linarith
  have h:=square_energy n q w hq
  have d (i j) : dist (q i) (q j)= (1/2:ℝ)*dist (p i) (p j) := by
    simp only [q,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  simp_rw [d] at h
  have eq : energy (fun i j => (1/2:ℝ)*dist (p i) (p j)) w=(1/2:ℝ)*energy (fun i j => dist (p i) (p j)) w := by
    simp only [energy,Finset.mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intros;ring
  rw [eq] at h
  linarith
abbrev scale : ℝ := 1/1000
abbrev wide : ℝ := 199/100
abbrev narrow : ℝ := 1/100
def corners (a b : ℝ) : Fin 4 → ℂ := ![⟨-a,-b⟩,⟨-a,b⟩,⟨a,-b⟩,⟨a,b⟩]
theorem reciprocal_kernel (z y : ℂ) : exp (-(scale*dist z y)) ≤
    1/(1+scale*max |z.re-y.re| |z.im-y.im|) := by
  let d := max |z.re-y.re| |z.im-y.im|
  have hd : 0≤d := (abs_nonneg _).trans (le_max_left ..)
  have hdist : d≤dist z y := by
    rw [dist_eq_norm];exact max_le (Complex.abs_re_le_norm (z-y)) (Complex.abs_im_le_norm (z-y))
  change _≤1/(1+scale*d)
  rw [exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by dsimp [scale];positivity)
  linarith only [Real.add_one_le_exp (scale*dist z y), mul_le_mul_of_nonneg_left hdist (by norm_num [scale] : 0≤scale)]
theorem corner_lower {a b : ℝ} (shape : (a=wide ∧ b=narrow) ∨ (a=narrow ∧ b=wide)) :
    100199/100000 ≤ maximumDiversity (rect a b) scale := by
  let p := corners a b
  let w := fun _ : Fin 4 => (1/4:ℝ)
  let E := energy (fun i j => exp (-(scale*dist (p i) (p j)))) w
  have hp (i) : p i∈rect a b := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> norm_num [p,corners,rect,wide,narrow]
  have sumw : ∑ i,w i=1 := by norm_num [w]
  have he : 0<E := by
    unfold E energy
    apply Finset.sum_pos
    · intro i _
      apply Finset.sum_pos
      · intro j _; dsimp [w];positivity
      · exact univ_nonempty
    · exact univ_nonempty
  have cmp : E ≤ ∑ i : Fin 4, ∑ j : Fin 4, w i*w j* (1/(1+scale*max |(p i).re-(p j).re| |(p i).im-(p j).im|)) := by
    apply sum_le_sum;intro i _
    apply sum_le_sum;intro j _
    exact mul_le_mul_of_nonneg_left (reciprocal_kernel _ _) (by dsimp [w];positivity)
  have upper : E≤100000/100199 := by
    apply cmp.trans
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [p,w,corners,scale,wide,narrow,Fin.sum_univ_four,max_def]
  have member : E⁻¹∈positiveRatios (rect a b) scale :=
    Or.inr ⟨4,p,w,hp,by intro i;norm_num [w],sumw,he,rfl⟩
  apply le_trans _ (le_csSup ((bounded_ratios (expanded_energy (a:=a) (b:=b) (by rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [wide,narrow]) (by rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [wide,narrow])) (by norm_num [scale])).mono (positive_subset _ _)) member)
  rw [inv_eq_one_div,le_div_iff₀ he];linarith
theorem square_upper : magnitude (rect 1 1) scale≤48000/47905 := by
  apply (magnitude_upper square_energy (by norm_num [scale])).trans
  have h := add_one_le_exp (-(scale*(95/48)))
  rw [exp_neg] at h
  have hp := exp_pos (scale*(95/48))
  rw [inv_eq_one_div,le_div_iff₀ hp] at h
  dsimp [scale] at *
  linarith
theorem euclidean_counterexample :
    midpoints (rect wide narrow) (rect narrow wide)=rect 1 1 ∧
    ∀ F∈({magnitude,maximumDiversity} : Set (Set ℂ→ℝ→ℝ)),
      F (rect 1 1) scale≤48000/47905 ∧ (48000:ℝ)/47905<100199/100000 ∧
      100199/100000≤√(F (rect wide narrow) scale*F (rect narrow wide) scale) := by
  refine ⟨midpoint_rect (by norm_num [wide]) (by norm_num [narrow]) (by norm_num [wide,narrow]),?_⟩
  have hl := corner_lower (Or.inl ⟨rfl,rfl⟩)
  have hr := corner_lower (Or.inr ⟨rfl,rfl⟩)
  have dl := diversity_le (expanded_energy (a:=wide) (b:=narrow) (by norm_num [wide]) (by norm_num [narrow])) (t:=scale) (by norm_num [scale])
  have dr := diversity_le (expanded_energy (a:=narrow) (b:=wide) (by norm_num [narrow]) (by norm_num [wide])) (t:=scale) (by norm_num [scale])
  have gm {x y : ℝ} (hx : 100199/100000≤x) (hy : 100199/100000≤y) : 100199/100000≤√(x*y) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul hx hy (by norm_num) (by linarith)
  rintro F (rfl|h)
  · exact ⟨square_upper,by norm_num,gm (hl.trans dl) (hr.trans dr)⟩
  · rcases Set.mem_singleton_iff.mp h with rfl
    exact ⟨(diversity_le square_energy (by norm_num [scale])).trans square_upper,by norm_num,gm hl hr⟩
end RectangleMagnitude
namespace RectangleMagnitude
open FirstMagnitude Matrix Finset Real
def pEnergyBound (p : ℝ) (S : Set ℂ) (C : ℝ) := ∀ (n : ℕ) (x : Fin n→ℂ) (a : Fin n→ℝ), (∀ i,x i∈S) →
    energy (fun i j=>lpNorm p (x i-x j)) a≤C*(∑ i,a i)^2
def pRatios (positive : Bool) (p : ℝ) (S : Set ℂ) (t : ℝ) : Set ℝ := {r | r=0 ∨
  ∃ (n : ℕ) (x : Fin n→ℂ) (a : Fin n→ℝ), (∀ i,x i∈S) ∧ (positive=true→∀ i,0≤a i) ∧ ∑ i,a i=1 ∧
  0<energy (fun i j => exp (-(t*lpNorm p (x i-x j)))) a ∧ r=(energy (fun i j=>exp (-(t*lpNorm p (x i-x j)))) a)⁻¹}
def pQuantity (positive : Bool) (p : ℝ) (S : Set ℂ) (t : ℝ) := sSup (pRatios positive p S t)
def lpMagnitude := pQuantity false
def lpMaximumDiversity := pQuantity true
theorem lp_neg (p : ℝ) (z : ℂ) : lpNorm p (-z)=lpNorm p z := by simp [lpNorm]
theorem p_exp_bound {S : Set ℂ} {p C t : ℝ} (hC : pEnergyBound p S C) (ht : 0≤t)
    {n : ℕ} (x : Fin n→ℂ) (a : Fin n→ℝ) (hS : ∀ i,x i∈S) :
    (∑ i,a i)^2≤exp (t*C)*energy (fun i j=>exp (-(t*lpNorm p (x i-x j)))) a := by
  let D:=fun i j => lpNorm p (x i-x j)
  have sym (i j) : D i j=D j i := by dsimp [D];rw [←lp_neg p (x i-x j),neg_sub]
  let H : Matrix (Fin n) (Fin n) ℝ:=Matrix.of fun i j=>C-D i j
  have hH : H.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [H,Matrix.conjTranspose_apply,sym j i]
    · intro w
      rw [star_trivial,←energy_quad]
      have e:=energy_scale_sub (fun _ _ : Fin n => (1:ℝ)) D C w
      simp only [energy_constant,one_mul,mul_one] at e
      change 0≤energy (fun i j=>C-D i j) w
      rw [e]
      exact sub_nonneg.mpr (hC n x w hS)
  have h:=(schur_exponential _ (hH.smul ht)).dotProduct_mulVec_nonneg a
  rw [star_trivial,←energy_quad] at h
  change 0≤energy (fun i j=>exp (t*(C-D i j))-1) a at h
  simp_rw [mul_sub,sub_eq_add_neg,exp_add] at h
  have e:=energy_scale_sub (fun i j=>exp (-(t*D i j))) (fun _ _=>1) (exp (t*C)) a
  simp only [energy_constant,one_mul] at e
  simp only [←sub_eq_add_neg] at h
  change _≤exp (t*C)*energy (fun i j=>exp (-(t*D i j))) a
  linarith only [e,h]
theorem p_upper {S : Set ℂ} {p C t : ℝ} (pos : Bool) (hC : pEnergyBound p S C) (ht : 0≤t) :
    exp (t*C)∈upperBounds (pRatios pos p S t) := by
  rintro r (rfl|⟨n,x,a,hx,_,ha,he,rfl⟩)
  · exact (exp_pos _).le
  · have h:=p_exp_bound hC ht x a hx
    rw [ha,one_pow] at h
    rwa [inv_eq_one_div,div_le_iff₀ he]
theorem lp_homogeneous {p k : ℝ} (hp : 0<p) (hk : 0≤k) (z : ℂ) :
    lpNorm p (k • z)=k*lpNorm p z := by
  simp only [lpNorm,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_nonneg hk,Real.mul_rpow hk (abs_nonneg _),←mul_add]
  rw [Real.mul_rpow (Real.rpow_nonneg hk _) (by positivity),←Real.rpow_mul hk]
  simp [hp.ne']
theorem p_expanded {p a b : ℝ} (hp : 1<p) (hp' : p≤2) (ha : a≤2) (hb : b≤2) :
    pEnergyBound p (rect a b) (2*(2-coefficient p/48)) := by
  intro n x w hx
  let y:=fun i=>(1/2:ℝ) • x i
  have hy (i) : y i∈rect 1 1 := by
    obtain ⟨hr,hi⟩:=hx i
    constructor <;> simp [y,Complex.real_smul,abs_mul] <;> linarith
  have h:=lp_gap hp hp' y w hy
  have d (i j) : lpNorm p (y i-y j)=(1/2:ℝ)*lpNorm p (x i-x j) := by
    dsimp only [y];rw [←smul_sub,lp_homogeneous (by linarith) (by norm_num)]
  simp_rw [d] at h
  have e:=energy_linear w (fun i j=>lpNorm p (x i-x j)) (fun _ _ => 0) (1/2) 0
  simp only [zero_mul,add_zero] at e
  rw [e] at h;linarith
theorem axis_norm {p : ℝ} (hp : 0<p) (r : ℝ) :
    lpNorm p ⟨r,0⟩=|r| ∧ lpNorm p ⟨0,r⟩=|r| := by
  simp [lpNorm,Real.zero_rpow hp.ne',←Real.rpow_mul (abs_nonneg r),hp.ne']
theorem two_point {p t d : ℝ} (ht : 0≤t) (hd : 0≤d) (pos : Bool) {S : Set ℂ}
    {C : ℝ} (bound : pEnergyBound p S C) (a b : ℂ) (ha : a∈S) (hb : b∈S)
    (hab : lpNorm p (a-b)=d) (hp : 0<p) :
    (2/(1+exp (-(t*d))))≤pQuantity pos p S t := by
  let x : Fin 2→ℂ := ![a,b]
  let w := fun _ : Fin 2 => (1/2:ℝ)
  have hx (i) : x i∈S := by fin_cases i <;> simp [x,ha,hb]
  have hba : lpNorm p (b-a)=d := by rw [←neg_sub a b,lp_neg,hab]
  have hzero : lpNorm p 0=0 := by simp [lpNorm,Real.zero_rpow hp.ne',Real.zero_rpow (inv_ne_zero hp.ne')]
  have eq : energy (fun i j=>exp (-(t*lpNorm p (x i-x j)))) w=(1+exp (-(t*d)))/2 := by
    simp [energy,Fin.sum_univ_two,w,x,hzero,hab,hba];ring
  have he : 0<(1+exp (-(t*d)))/2 := by positivity
  have mem : ((1+exp (-(t*d)))/2)⁻¹∈pRatios pos p S t := by
    refine Or.inr ⟨2,x,w,hx,fun _ i => by norm_num [w],by norm_num [w],?_,?_⟩ <;> rw [eq] <;> assumption
  have v:=le_csSup (s:=pRatios pos p S t) ⟨_,p_upper pos bound ht⟩ mem
  simpa [inv_div,pQuantity] using v
end RectangleMagnitude
namespace RectangleMagnitude
open Real Set
theorem positive_scales {d : ℝ} (hd : 0<d) (hd' : d≤1) :
    let t:=d/100
    let a:=2-d/2
    let M:=2-d
    exp (t*M)<2/(1+exp (-(t*(2*a)))) := by
  let t:=d/100
  let a:=2-d/2
  let M:=2-d
  have ht : 0<t := by dsimp [t];positivity
  have a0 : 0<a := by dsimp [a];linarith
  have M0 : 0<M := by dsimp [M];linarith
  have small : t*(2*a*M)<a-M := by
    have k:=mul_le_mul (show a≤2 by dsimp [a];linarith) (show M≤2 by dsimp [M];linarith) M0.le (by norm_num : (0:ℝ)≤2)
    have c:=mul_le_mul_of_nonneg_left k ht.le
    change t*(2*a*M)<(2-d/2)-(2-d)
    dsimp only [t] at *
    linarith only [c,hd]
  have denom : 0<1+t*(2*a) := by positivity
  have rational : (1+1/(1+t*(2*a)))/2<1-t*M := by
    field_simp [denom.ne']
    nlinarith only [mul_lt_mul_of_pos_right small ht]
  have ke : exp (-(t*(2*a)))≤1/(1+t*(2*a)) := by
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le denom
    linarith only [add_one_le_exp (t*(2*a))]
  have sep : (1+exp (-(t*(2*a))))/2<exp (-(t*M)) := by
    linarith only [ke,rational,add_one_le_exp (-(t*M))]
  rw [exp_neg (t*M),inv_eq_one_div,lt_div_iff₀ (exp_pos _)] at sep
  change exp (t*M)<2/(1+exp (-(t*(2*a))))
  rw [lt_div_iff₀ (by positivity)]
  linarith only [sep]
theorem rectangle_axis {p a e t : ℝ} (hp : 1<p) (hp' : p≤2) (ha : 0≤a) (ha' : a≤2)
    (he : 0≤e) (he' : e≤2) (ht : 0≤t) (b : Bool) :
    2/(1+exp (-(t*(2*a))))≤pQuantity b p (rect a e) t ∧
    2/(1+exp (-(t*(2*a))))≤pQuantity b p (rect e a) t := by
  have hp0 : 0<p := by linarith
  have axis:=axis_norm hp0 (2*a)
  rw [abs_of_nonneg (by positivity)] at axis
  constructor
  · apply two_point ht (by positivity) b (p_expanded hp hp' ha' he') (⟨a,0⟩ : ℂ) ⟨-a,0⟩
    · simp [rect,abs_of_nonneg ha,he]
    · simp [rect,abs_of_nonneg ha,he]
    · convert axis.1 using 2
      apply Complex.ext <;> simp <;> ring
    · exact hp0
  · apply two_point ht (by positivity) b (p_expanded hp hp' he' ha') (⟨0,a⟩ : ℂ) ⟨0,-a⟩
    · simp [rect,abs_of_nonneg ha,he]
    · simp [rect,abs_of_nonneg ha,he]
    · convert axis.2 using 2
      apply Complex.ext <;> simp <;> ring
    · exact hp0
theorem all_exponents {p : ℝ} (hp : 1<p) (hp' : p≤2) :
    ∃ e t : ℝ, 0<e ∧ e<1 ∧ 0<t ∧ midpoints (rect (2-e) e) (rect e (2-e))=rect 1 1 ∧
    ∀ F∈({lpMagnitude p,lpMaximumDiversity p} : Set (Set ℂ→ℝ→ℝ)),
      F (rect 1 1) t < √(F (rect (2-e) e) t*F (rect e (2-e)) t) := by
  let d:=coefficient p/48
  let e:=d/2
  let t:=d/100
  have hd : 0<d := by dsimp [d,coefficient];linarith
  have hd' : d≤1 := by dsimp [d,coefficient];linarith
  have he : 0<e := by dsimp [e];positivity
  have he' : e<1 := by dsimp [e];linarith
  have ht : 0<t := by dsimp [t];positivity
  have ha : 0≤2-e := by linarith
  have sep:=positive_scales hd hd'
  change exp (t*(2-d))<2/(1+exp (-(t*(2*(2-e))))) at sep
  have sqB : pEnergyBound p (rect 1 1) (2-d) := by intro n x a hx;exact lp_gap hp hp' x a hx
  have v (b : Bool) : pQuantity b p (rect 1 1) t<√(pQuantity b p (rect (2-e) e) t*pQuantity b p (rect e (2-e)) t) := by
    have up:=csSup_le (s:=pRatios b p (rect 1 1) t) ⟨0,Or.inl rfl⟩ (p_upper b sqB ht.le)
    have ⟨l,r⟩:=rectangle_axis hp hp' ha (by linarith) he.le (by linarith) ht.le b
    apply lt_of_le_of_lt up
    apply sep.trans_le
    apply le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul l r (by positivity) (le_trans (by positivity) l)
  refine ⟨e,t,he,he',ht,midpoint_rect ha he.le (by ring),?_⟩
  rintro F (rfl|h)
  · exact v false
  · rcases Set.mem_singleton_iff.mp h with rfl;exact v true
end RectangleMagnitude
