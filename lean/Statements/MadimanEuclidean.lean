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

@[expose] public section
noncomputable section

section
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
end

section
namespace FirstMagnitude
open MeasureTheory Finset Set
variable {ι : Type*} [Fintype ι]
abbrev interval (a b : ℝ) := volume.restrict (Ioc a b)

def cut (x s : ℝ) : ℝ := if x<s then 1 else 0
def cumulative (w x : ι→ℝ) (s : ℝ) := ∑ i,w i*cut (x i) s

theorem cut_integrable (a b x : ℝ) : Integrable (cut x) (interval a b) := by
  exact (integrable_const (1:ℝ)).indicator measurableSet_Ioi

theorem separation {a b x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) :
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

theorem cut_integral {a b x : ℝ} (hx : x∈Icc a b) :
    (∫ s,cut x s ∂interval a b)=b-x := by
  change (∫ s,(Ioi x).indicator (fun _ => (1:ℝ)) s ∂interval a b)=_
  rw [integral_indicator measurableSet_Ioi,setIntegral_const]
  have eq : Ioi x∩Ioc a b=Ioc x b := by ext; simp [Set.mem_Ioc]; grind
  simp [Measure.real,Measure.restrict_apply measurableSet_Ioi,eq,Real.volume_Ioc,sub_nonneg.mpr hx.2]

theorem cumulative_integrable (a b : ℝ) (w x : ι→ℝ) : Integrable (cumulative w x) (interval a b) :=
  integrable_finsetSum _ fun i _ => (cut_integrable _ _ _).const_mul _

theorem cumulative_integral {a b : ℝ} (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    (∫ s,cumulative w x s ∂interval a b)=b*(∑ i,w i)-∑ i,w i*x i := by
  unfold cumulative
  rw [integral_finsetSum _ fun i _ => (cut_integrable _ _ _).const_mul _]
  simp_rw [integral_const_mul,cut_integral (hx _),mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,mul_comm]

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

theorem line_energy {a b : ℝ} (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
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

/-- A projected signed finite mass loses energy at least in proportion to
the squared discrepancy between its first moment and the interval midpoint. -/
theorem first_moment_deficit {a b : ℝ} (hab : a<b) (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    2*((∑ i,w i*x i)-(∑ i,w i)*((a+b)/2))^2 ≤
      (b-a)*((b-a)/2*(∑ i,w i)^2 - energy (fun i j => |x i-x j|) w) := by
  let f := cumulative w x
  let μ := interval a b
  let c := (∫ s,f s ∂μ)/(b-a)
  have hf := cumulative_integrable a b w x
  have hf2 := cumulative_sq_integrable a b w x
  have nn := integral_nonneg (μ:=μ) (fun s => sq_nonneg (f s-c))
  have e (s : ℝ) : (f s-c)^2=(f s)^2-(2*c)*f s+c^2 := by ring
  simp_rw [e] at nn
  change Integrable f μ at hf
  change Integrable (fun s => (f s)^2) μ at hf2
  have hlin : Integrable (fun s => (2*c)*f s) μ := hf.const_mul _
  have hsub : Integrable (fun s => (f s)^2-(2*c)*f s) μ := hf2.sub hlin
  rw [integral_add hsub (integrable_const _),integral_sub hf2 hlin,
    integral_const_mul,integral_const] at nn
  have mu : μ.real univ=b-a := by simp [μ,interval,Measure.real,Real.volume_Ioc,hab.le]
  rw [mu,smul_eq_mul] at nn
  dsimp [c,f,μ] at nn
  rw [cumulative_integral w x hx] at nn
  rw [line_energy w x hx,cumulative_integral w x hx]
  field_simp [sub_ne_zero.mpr hab.ne'] at nn
  nlinarith only [nn,sub_pos.mpr hab]

end FirstMagnitude
end

section
namespace FirstMagnitude
open MeasureTheory Set Finset Filter
variable {ι : Type*} [Fintype ι]

theorem integral_square_lower {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α→ℝ} (hf : Integrable f μ) (h2 : Integrable (fun x => (f x)^2) μ) (hm : 0<μ.real univ) :
    (∫ x,f x ∂μ)^2 ≤ μ.real univ*(∫ x,(f x)^2 ∂μ) := by
  let c := (∫ x,f x ∂μ)/μ.real univ
  have h := integral_nonneg (μ:=μ) fun x => sq_nonneg (f x-c)
  have e (x : α) : (f x-c)^2=(f x)^2-2*c*f x+c^2 := by ring
  have hsub : Integrable (fun x => (f x)^2-2*c*f x) μ := h2.sub (hf.const_mul _)
  simp_rw [e] at h
  rw [integral_add hsub (integrable_const (c^2)),integral_sub h2 (hf.const_mul (2*c)),integral_const_mul,
    integral_const,smul_eq_mul] at h
  dsimp [c] at h
  field_simp at h
  nlinarith only [h,hm]

theorem line_exact_deficit {a b : ℝ} (hab : a≤b) (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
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

theorem weighted_cut_interval {a b x : ℝ} (hx : x∈Icc a b) :
    (∫ s,s*cut x s ∂interval a b)=(b^2-x^2)/2 := by
  have eq : (fun s : ℝ => s*cut x s)=(Ioi x).indicator (fun s => s) := by
    funext s
    by_cases h : x<s <;> simp [Set.indicator,cut,h]
  have sub : Ioi x∩Ioc a b=Ioc x b := by ext; simp [Set.mem_Ioc];grind
  rw [eq,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,sub]
  exact interval_identity hx.2

theorem second_moment_deficit {a b R : ℝ} (hab : a<b) (ha : -R≤a) (hb : b≤R)
    (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    ((∑ i,w i*(x i)^2)-(∑ i,w i)*((a^2+b^2)/2))^2 ≤
      (2*R^2*(b-a))*((b-a)/2*(∑ i,w i)^2-energy (fun i j => |x i-x j|) w) := by
  let μ := interval a b
  let m := ∑ i,w i
  let f (s : ℝ) := cumulative w x s-m/2
  have hf : Integrable f μ := (cumulative_integrable a b w x).sub (integrable_const _)
  have h2 : Integrable (fun s => (f s)^2) μ := by
    have i2 := cumulative_sq_integrable a b w x
    have h : Integrable (fun s => (cumulative w x s)^2-m*cumulative w x s+(m/2)^2) μ :=
      (i2.sub ((cumulative_integrable a b w x).const_mul _)).add (integrable_const _)
    exact h.congr (.of_forall fun s => by dsimp [f];ring)
  have bound : ∀ᵐ s ∂μ,‖s‖≤R := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
    exact abs_le.mpr ⟨ha.trans hs.1.le,hs.2.trans hb⟩
  have hsf : Integrable (fun s => s*f s) μ := hf.bdd_mul measurable_id.aestronglyMeasurable bound
  have b2 : ∀ᵐ s ∂μ,‖s^2‖≤R^2 := bound.mono fun s hs => by simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hsf2 : Integrable (fun s => (s*f s)^2) μ := by simpa [mul_pow] using h2.bdd_mul (measurable_id.pow_const 2).aestronglyMeasurable b2
  have mass : μ.real univ=b-a := by simp [μ,interval,Measure.real,Real.volume_Ioc,hab.le]
  have j := integral_square_lower μ hsf hsf2 (mass ▸ sub_pos.mpr hab)
  have upper : (∫ s,(s*f s)^2 ∂μ) ≤ R^2*∫ s,(f s)^2 ∂μ := by
    rw [←integral_const_mul]
    apply integral_mono_ae hsf2 (h2.const_mul _)
    filter_upwards [b2] with s hs
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hs) (sq_nonneg _)
  have inner : (∫ s,s*f s ∂μ)=
      (m*((a^2+b^2)/2)-(∑ i,w i*(x i)^2))/2 := by
    have term (i : ι) : Integrable (fun s => w i*(s*cut (x i) s)) μ :=
      ((cut_integrable a b (x i)).bdd_mul measurable_id.aestronglyMeasurable bound).const_mul _
    have id (s : ℝ) : s*f s= (∑ i,w i*(s*cut (x i) s)) - (m/2)*s := by
      dsimp [f,cumulative];rw [mul_sub,Finset.mul_sum];congr 1 <;> first | ring | apply Finset.sum_congr rfl;intros;ring
    simp_rw [id]
    have iid : Integrable (fun s : ℝ => s) μ := (integrable_const R).mono' measurable_id.aestronglyMeasurable bound
    rw [integral_sub (integrable_finsetSum _ fun i _ => term i) (iid.const_mul _),integral_finsetSum _ fun i _ => term i,
      integral_const_mul]
    dsimp only [μ]
    simp_rw [integral_const_mul,weighted_cut_interval (hx _),interval_identity hab.le]
    dsimp [m]
    rw [Finset.sum_mul]
    have localid (i : ι) : w i*((b^2-(x i)^2)/2)=(b^2/2)*w i-(w i*(x i)^2)/2 := by ring
    simp_rw [localid,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div]
    simp only [←Finset.sum_mul]
    ring
  rw [inner,mass] at j
  rw [line_exact_deficit hab.le w x hx]
  change _≤2*R^2*(b-a)*(2*∫ s,(f s)^2 ∂μ)
  nlinarith only [j,mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr hab.le)]
end FirstMagnitude
end

section
namespace RectangleDirections
open Real MeasureTheory Set intervalIntegral
open scoped Real
abbrev h := π/3
def proj (s : ℝ) (z : ℂ) := z.re*cos s+z.im*sin s

theorem proj_sub (s : ℝ) (x y : ℂ) : proj s (x-y)=proj s x-proj s y := by simp [proj];ring
theorem proj_polar (s : ℝ) (x : ℂ) : proj s x=‖x‖*cos (s-x.arg) := by
  rw [cos_sub,mul_add,←mul_assoc,←mul_assoc]
  unfold proj
  nlinarith only [congrArg (fun z : ℝ => z*cos s) (Complex.norm_mul_cos_arg x),congrArg (fun z : ℝ => z*sin s) (Complex.norm_mul_sin_arg x)]
theorem proj_shift (s : ℝ) (x : ℂ) : proj (s+π) x= -proj s x := by simp [proj];ring

theorem integral_abs_cos (t : ℝ) : (∫ s in t..t+π, |cos s|)=2 := by
  have period : Function.Periodic (fun s : ℝ => |cos s|) π := fun s => by simp
  rw [period.intervalIntegral_add_eq t (-(π/2)),show -(π/2)+π=π/2 by ring]
  have eq : (∫ s in -(π/2)..π/2, |cos s|)=∫ s in -(π/2)..π/2,cos s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have m : s∈Icc (-(π/2)) (π/2) := by simpa [uIcc_of_le (by linarith [pi_pos] : -(π/2)≤π/2)] using hs
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc (by simpa [neg_div] using m))
  norm_num [eq,integral_cos]

theorem absolute_average (z : ℂ) : (∫ s in (0:ℝ)..π, |proj s z|)=2*‖z‖ := by
  simp_rw [proj_polar,abs_mul,abs_of_nonneg (norm_nonneg _)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right (f:=fun s=>|cos s|)]
  have h := integral_abs_cos (0-z.arg)
  rw [show π-z.arg=0-z.arg+π by ring,h,mul_comm]

theorem three_projections (z : ℂ) :
    (∫ s in (0:ℝ)..h, abs (proj s z)+abs (proj (s+2*h) z)+abs (proj (s-2*h) z))=2*‖z‖ := by
  let f (s : ℝ) := abs (proj s z)
  have cf : Continuous f := by unfold f proj;fun_prop
  have same (s : ℝ) : f (s-2*h)=f (s+h) := by
    have eq : s+h=(s-2*h)+π := by dsimp [h];ring
    simp [f,eq,proj_shift]
  change (∫ s in (0:ℝ)..h,f s+f (s+2*h)+f (s-2*h))=_
  simp_rw [same]
  have ca (d : ℝ) : Continuous (fun s => f (s+d)) := cf.comp (continuous_id.add continuous_const)
  have cb : Continuous (fun s => f s+f (s+2*h)) := cf.add (ca _)
  rw [intervalIntegral.integral_add (cb.intervalIntegrable ..) ((ca h).intervalIntegrable ..),
    intervalIntegral.integral_add (cf.intervalIntegrable ..) ((ca _).intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right]
  simp only [zero_add]
  have t1 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 h) (cf.intervalIntegrable h (h+h))
  have t2 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 (h+h)) (cf.intervalIntegrable (h+h) π)
  rw [show h+2*h=π by dsimp [h];ring,show 2*h=h+h by ring]
  linarith only [t1,t2,absolute_average z]

def hi (s : ℝ) := cos s
def lo (s : ℝ) := cos (s+2*h)
def mid (s : ℝ) := (hi s+lo s)/2
def width (s : ℝ) := hi s-lo s

theorem cos_two_h : cos (2*h)= -(1/2:ℝ) := by
  rw [show 2*h=π-π/3 by dsimp [h];ring,cos_pi_sub,cos_pi_div_three]
theorem sin_two_h : sin (2*h)=sqrt 3/2 := by
  rw [show 2*h=π-π/3 by dsimp [h];ring,sin_pi_sub,sin_pi_div_three]
theorem mid_eq (s : ℝ) : mid s=cos (s+h)/2 := by
  simp [mid,hi,lo,cos_add,cos_two_h,sin_two_h,h,cos_pi_div_three,sin_pi_div_three]
  ring

theorem vertex_order {s : ℝ} (hs : s∈Icc 0 h) :
    lo s≤cos (s-2*h) ∧ cos (s-2*h)≤hi s ∧ lo s<hi s := by
  have p := pi_pos
  have a : s≤2*h := by dsimp [h] at *;linarith [hs.2]
  have b : 0≤s := hs.1
  have c : s+2*h≤π := by dsimp [h] at *;linarith [hs.2]
  have l := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr a) c (show 2*h-s≤s+2*h by linarith)
  have m := cos_le_cos_of_nonneg_of_le_pi b (by dsimp [h] at *;linarith : 2*h-s≤π) (show s≤2*h-s by linarith [hs.2])
  have r := strictAntiOn_cos (show s∈Icc 0 π from ⟨b,by dsimp [h] at *;linarith [hs.2]⟩) (show s+2*h∈Icc 0 π from ⟨by dsimp [h];linarith,c⟩) (show s<s+2*h by dsimp [h];linarith)
  rw [←cos_neg (s-2*h),neg_sub]
  exact ⟨l,m,r⟩

theorem width_le (s : ℝ) : width s≤sqrt 3 := by
  have e : width s=sqrt 3*sin (s+h) := by
    simp only [width,hi,lo,cos_add,cos_two_h,sin_two_h,sin_add,h,cos_pi_div_three,sin_pi_div_three]
    nlinarith only [congrArg (fun r : ℝ => r*cos s) (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))]
  rw [e]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (sin_le_one _)

theorem integrated_width : (∫ s in (0:ℝ)..h,width s)=sqrt 3 := by
  unfold width hi lo
  have c : Continuous (fun s : ℝ => cos (s+2*h)) := by fun_prop
  rw [intervalIntegral.integral_sub (continuous_cos.intervalIntegrable ..) (c.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right,integral_cos,integral_cos]
  rw [show h+2*h=π by dsimp [h];ring]
  simp [h,sin_pi_div_three,sin_two_h]

theorem integrated_mid : (∫ s in (0:ℝ)..h,(mid s)^2)=π/24-sqrt 3/16 := by
  simp_rw [mid_eq,div_pow]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_add_right (f:=fun s => (cos s)^2),integral_cos_sq]
  simp only [zero_add,←two_mul,cos_two_h,sin_two_h,h,cos_pi_div_three,sin_pi_div_three]
  ring
end RectangleDirections
end

section
namespace RectangleMagnitude
open FirstMagnitude RectangleDirections MeasureTheory Set Real Finset
variable {ι : Type*} [Fintype ι]

/-- A centered projection loses at least one quarter of its squared second-moment mismatch
when the cube of its support radius is at most three. The estimate is homogeneous in the weights. -/
theorem line_moment {H : ℝ} (pos : 0<H) (small : H^3≤3) (w x : ι→ℝ)
    (inside : ∀ i,x i∈Icc (-H) H) :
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

end RectangleMagnitude
end

section
namespace RectangleMagnitude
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

theorem quadrant_bounds {s : ℝ} (hs : s∈Icc 0 quadrant) :
    0≤cos s ∧ 0≤sin s ∧ 0<H s ∧ (H s)^3≤3 := by
  have c := cos_nonneg_of_mem_Icc (show s∈Icc (-(π/2)) (π/2) from ⟨by linarith [hs.1,pi_pos],hs.2⟩)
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

theorem quadrant_support {s : ℝ} (hs : s∈Icc 0 quadrant) {z : ℂ} (hz : z∈rect 1 1) :
    proj s z∈Icc (-H s) (H s) ∧ proj (s+quadrant) z∈Icc (-H s) (H s) := by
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
    {s : ℝ} (hs : s∈Icc 0 quadrant) :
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

end RectangleMagnitude
end

section
namespace RectangleMagnitude
open FirstMagnitude Real Finset Set
variable {X : Type*} [PseudoMetricSpace X]

/-- Inverse kernel energies of finitely supported probability measures. -/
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

/-- The set of midpoints, equivalently the half-dilation of the Minkowski sum. -/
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
end
