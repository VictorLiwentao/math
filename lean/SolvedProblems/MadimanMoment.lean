module

public import SolvedProblems.MadimanAngularProjections

@[expose] public section
noncomputable section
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
