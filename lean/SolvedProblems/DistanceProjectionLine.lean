module

public import SolvedProblems.DistanceEnergyMagnitude
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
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
