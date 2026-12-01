module

public import SolvedProblems.DistanceProjectionLine
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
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
