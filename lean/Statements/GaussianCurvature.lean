module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

section

namespace CurvatureRotation
noncomputable section
open Real Filter Topology

abbrev Ray := ℝ × ℝ
def coords (v : Ray) : ℝ × ℝ := (v.1*cos v.2,v.1*sin v.2)
/-- Standard planar Gaussian ReLU second moment for two polar rays whose angle
coordinates differ by at most pi. -/
def kernel (u v : Ray) : ℝ :=
  let a := |u.2-v.2|
  u.1*v.1*(sin a+(π-a)*cos a)/(2*π)

def r (t : ℝ) := Real.sqrt (1+t^2)
def x₁ (t : ℝ) : Ray := (r t,arctan t)
def x₂ (t : ℝ) : Ray := (r t,π/2+arctan t)
def e₁ : Ray := (1,0)
def e₂ : Ray := (1,π/2)

/-- Half the squared population residual, expanded into its ten Gaussian pair moments. -/
def loss (t : ℝ) : ℝ :=
  (kernel (x₁ t) (x₁ t) + kernel (x₂ t) (x₂ t) + 2*kernel (x₁ t) (x₂ t) +
   kernel e₁ e₁ + kernel e₂ e₂ + 2*kernel e₁ e₂ -
   2*(kernel (x₁ t) e₁ + kernel (x₁ t) e₂ + kernel (x₂ t) e₁ + kernel (x₂ t) e₂))/2

theorem radius_pos (t : ℝ) : 0 < r t := by unfold r; positivity
theorem radius_sq (t : ℝ) : (r t)^2 = 1+t^2 := Real.sq_sqrt (by positivity)

theorem cartesian (t : ℝ) :
    coords (x₁ t) = (1,t) ∧ coords (x₂ t) = (-t,1) := by
  have ne := (radius_pos t).ne'
  simp only [coords,x₁,x₂,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two,
    zero_mul,one_mul,zero_sub,add_zero,cos_arctan,sin_arctan]
  change (r t * (1/r t), r t * (t/r t)) = _ ∧ (r t * -(t/r t),r t*(1/r t)) = _
  constructor <;> apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem self (v : Ray) : kernel v v = v.1^2/2 := by
  simp [kernel,pow_two]; field_simp

theorem orth (v w : Ray) (h : |v.2-w.2| = π/2) : kernel v w = v.1*w.1/(2*π) := by
  simp [kernel,h]

theorem cross_sum {t : ℝ} (ht : 0<t) :
    kernel (x₁ t) e₁ + kernel (x₁ t) e₂ + kernel (x₂ t) e₁ + kernel (x₂ t) e₂ =
    (2*(t+π-arctan t)+2+2*t*arctan t)/(2*π) := by
  have ha := (arctan_pos.mpr ht).le
  have hb := (arctan_lt_pi_div_two t).le
  have hc : 0 ≤ π/2+arctan t := by linarith [Real.pi_pos]
  simp only [kernel,e₁,e₂,x₁,x₂,sub_zero,add_sub_cancel_left,
    abs_of_nonneg ha,abs_of_nonneg hc,abs_of_nonpos (sub_nonpos.mpr hb)]
  rw [neg_sub,sin_sub,cos_sub,sin_add,cos_add]
  simp only [sin_pi_div_two,cos_pi_div_two,one_mul,mul_one,zero_mul,
    add_zero,zero_add,sub_zero,zero_sub,cos_arctan,sin_arctan]
  rw [← show r t = √(1+t^2) from rfl]
  have ne := (radius_pos t).ne'
  field_simp
  <;> ring

def formula (t : ℝ) := (1/2+1/(2*π))*t^2-(t-arctan t+t*arctan t)/π

theorem loss_formula {t : ℝ} (ht : 0<t) : loss t = formula t := by
  have h : |(x₁ t).2-(x₂ t).2| = π/2 := by
    change |arctan t-(π/2+arctan t)| = _
    rw [sub_add_cancel_right,abs_neg,abs_of_nonneg (by positivity)]
  have h' : |e₁.2-e₂.2| = π/2 := by simp [e₁,e₂]; positivity
  rw [loss,self,self,self,self,orth _ _ h,orth _ _ h',cross_sum ht]
  simp only [x₁,x₂,e₁,e₂,one_pow,one_mul]
  unfold formula
  have rs := radius_sq t
  field_simp
  <;> nlinarith only [rs,congrArg (fun z : ℝ => z*π) rs]

def first (t : ℝ) := (1/2+1/(2*π))*(2*t)-
  ((1-1/(1+t^2))+(arctan t+t*(1/(1+t^2))))/π
def second (t : ℝ) := 1-1/π+(2/π)*(1-(1+t)/(1+t^2)^2)

theorem d_formula (t : ℝ) : HasDerivAt formula (first t) t := by
  have id := hasDerivAt_id t
  have h := (((id.pow 2).const_mul (1/2+1/(2*π))).sub
    (((id.sub (Real.hasDerivAt_arctan t)).add (id.mul (Real.hasDerivAt_arctan t))).div_const π))
  convert h using 1
  · ext x; simp [formula]
  · simp [first]

theorem d_first (t : ℝ) : HasDerivAt first (second t) t := by
  have id := hasDerivAt_id t
  have df := ((id.pow 2).const_add 1).inv (by dsimp; positivity)
  have h := (((id.const_mul 2).const_mul (1/2+1/(2*π))).sub
    (((df.const_sub 1).add ((Real.hasDerivAt_arctan t).add (id.mul df))).div_const π))
  convert h using 1
  · ext x; simp [first,one_div]
  · unfold second; simp; field_simp; ring

/-- The analytic extension gives the true curvature along the affine direction
between the minimizing rows and the perturbed rows. -/
theorem rotation_second {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun z => loss (t*(1+z)))) 0 = t^2 * second t := by
  let line (z : ℝ) := t*(1+z)
  have lineD (z : ℝ) : HasDerivAt line t z := by
    convert (((hasDerivAt_id z).const_add 1).const_mul t) using 1 <;> simp [line]
  have dl (z : ℝ) (hz : 0 < line z) : deriv (loss ∘ line) z = first (line z)*t := by
    have stay : ∀ᶠ w in 𝓝 z, 0 < line w := (lineD z).continuousAt.eventually (lt_mem_nhds hz)
    apply HasDerivAt.deriv
    exact ((d_formula (line z)).comp z (lineD z)).congr_of_eventuallyEq
      (stay.mono fun w hw => loss_formula hw)
  have stay : ∀ᶠ w in 𝓝 0, 0 < line w :=
    (lineD 0).continuousAt.eventually (lt_mem_nhds (by simpa [line] using ht))
  have e : deriv (loss ∘ line) =ᶠ[𝓝 0] fun z => first (line z)*t := stay.mono dl
  change deriv (deriv (loss ∘ line)) 0 = _
  rw [e.deriv_eq]
  have finalD : HasDerivAt (fun z => first (line z)*t) (second (line 0)*t*t) 0 :=
    ((d_first (line 0)).comp 0 (lineD 0)).mul_const t
  rw [finalD.deriv]
  simp [line]; ring

theorem failure {t : ℝ} (ht : 0 < t) (small : t^3+2*t<1) :
    deriv (deriv (fun z => loss (t*(1+z)))) 0 < (1-1/π)*t^2 := by
  rw [rotation_second ht]
  have den : 0 < (1+t^2)^2 := by positivity
  have frac : 1 < (1+t)/(1+t^2)^2 := (lt_div_iff₀ den).mpr (by
    nlinarith [mul_lt_mul_of_pos_left small ht])
  have less : second t < 1-1/π := by
    unfold second
    nlinarith [mul_neg_of_pos_of_neg (by positivity : 0 < 2/π) (sub_neg.mpr frac)]
  nlinarith [mul_lt_mul_of_pos_left less (sq_pos_of_pos ht)]

theorem arbitrarily_close (ε : ℝ) (he : 0 < ε) :
    ∃ t, 0<t ∧ t<ε ∧ coords (x₁ t) = (1,t) ∧ coords (x₂ t) = (-t,1) ∧
      deriv (deriv (fun z => loss (t*(1+z)))) 0 < (1-1/π)*t^2 := by
  let t := min (ε/2) (1/4)
  have ht : 0<t := lt_min (by linarith) (by norm_num)
  have a : t ≤ ε/2 := min_le_left _ _
  have b : t ≤ 1/4 := min_le_right _ _
  have small : t^3+2*t<1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (sq_nonneg t), mul_nonneg (sub_nonneg.mpr b) ht.le]
  exact ⟨t,ht,by linarith,(cartesian t).1,(cartesian t).2,failure ht small⟩

end
end CurvatureRotation

end

section

namespace CurvatureRotation
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped Interval

def relu (x : ℝ) := max 0 x
def arcs (d x : ℝ) := relu (cos x)*relu (cos (x-d))

theorem arcs_cont (d : ℝ) : Continuous (arcs d) := by unfold arcs relu; fun_prop
theorem periodic (d : ℝ) : Function.Periodic (arcs d) (2*π) := by
  intro x
  simp [arcs,show x+2*π-d=(x-d)+2*π by ring]

theorem arc_int {d : ℝ} (h : 0 ≤ d) (h' : d ≤ π) :
    (∫ x in (-π/2)..(3*π/2), arcs d x) = (sin d+(π-d)*cos d)/2 := by
  let a := -π/2
  let b := d-π/2
  let c := π/2
  let u := 3*π/2
  have ab : a≤b := by dsimp [a,b]; linarith
  have bc : b≤c := by dsimp [b,c]; linarith
  have cu : c≤u := by dsimp [c,u]; linarith [pi_pos]
  have left : (∫ x in a..b, arcs d x) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=a) (b:=b)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ab] at hx
    have e : cos (x-d) ≤ 0 := by
      rw [← cos_neg,neg_sub]
      apply cos_nonpos_of_pi_div_two_le_of_le <;> dsimp [a,b] at hx <;> linarith [hx.1,hx.2]
    simp [arcs,relu,max_eq_left e]
  have right : (∫ x in c..u, arcs d x) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=c) (b:=u)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le cu] at hx
    have e : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hx.1 (by dsimp [u] at hx; linarith [hx.2])
    simp [arcs,relu,max_eq_left e]
  have middle : (∫ x in b..c, arcs d x) = ∫ x in b..c, cos x*cos (x-d) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le bc] at hx
    have e : 0 ≤ cos x := cos_nonneg_of_mem_Icc (by dsimp [b,c] at hx; constructor <;> linarith [hx.1,hx.2])
    have f : 0 ≤ cos (x-d) := cos_nonneg_of_mem_Icc (by dsimp [b,c] at hx; constructor <;> linarith [hx.1,hx.2])
    simp [arcs,relu,max_eq_right e,max_eq_right f]
  have anti (x : ℝ) : HasDerivAt (fun x => x*cos d/2 + sin (2*x-d)/4) (cos x*cos (x-d)) x := by
    have dr := (((hasDerivAt_id x).mul_const (cos d)).div_const 2).add
      ((((hasDerivAt_id x).const_mul 2).sub_const d).sin.div_const 4)
    change HasDerivAt (fun x => x*cos d/2 + sin (2*x-d)/4) _ x at dr
    convert dr using 1
    simp only [id_eq,one_mul,mul_one]
    have eq := two_mul_cos_mul_cos x (x-d)
    rw [show x-(x-d)=d by ring,show x+(x-d)=2*x-d by ring] at eq
    linarith
  have it := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=b) (b:=c)
    (fun x _ => anti x) ((show Continuous (fun x => cos x*cos (x-d)) by fun_prop).intervalIntegrable _ _)
  change (∫ x in a..u, arcs d x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((arcs_cont d).intervalIntegrable a b) ((arcs_cont d).intervalIntegrable b u),
      ← intervalIntegral.integral_add_adjacent_intervals
      ((arcs_cont d).intervalIntegrable b c) ((arcs_cont d).intervalIntegrable c u),
      left,right,zero_add,add_zero,middle,it]
  dsimp [b,c]
  rw [show 2*(π/2)-d=π-d by ring,show 2*(d-π/2)-d=d-π by ring,sin_pi_sub,sin_sub_pi]
  ring

def light (u : Ray) (z : ℝ × ℝ) :=
  relu ((coords u).1*z.1+(coords u).2*z.2)

def gaussianMoment (u v : Ray) :=
  ∫ z : ℝ × ℝ, (1/(2*π))*exp (-(z.1^2+z.2^2)/2)*light u z*light v z

theorem circle_integral {a b : ℝ} (h : a≤b) (span : b-a≤π) :
    (∫ x in Ioo (-π) π, relu (cos (x-a))*relu (cos (x-b))) =
      (sin (b-a)+(π-(b-a))*cos (b-a))/2 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  calc
    _ = ∫ x in (-π)..π, arcs (b-a) (x-a) := by
      apply intervalIntegral.integral_congr; intro x _
      simp [arcs,show x-a-(b-a)=x-b by ring]
    _ = ∫ x in (-π-a)..(π-a), arcs (b-a) x := intervalIntegral.integral_comp_sub_right _ _
    _ = ∫ x in (-π/2)..(3*π/2), arcs (b-a) x := by
      convert (periodic (b-a)).intervalIntegral_add_eq (-π-a) (-π/2) using 2 <;> ring
    _ = _ := arc_int (by linarith) span

theorem radial_moment : (∫ r in Ioi (0:ℝ), r^3*exp (-(r^2)/2)) = 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=3) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [show ((-(3+1))/2:ℝ) = -2 by norm_num,Real.Gamma_nat_eq_factorial,
    Real.Gamma_add_one] at h
  convert h using 2
  ring_nf

theorem light_polar {u : Ray} (hu : 0 ≤ u.1) (r θ : ℝ) (hr : 0 ≤ r) :
    light u (r*cos θ,r*sin θ) = r*u.1*relu (cos (θ-u.2)) := by
  unfold light coords relu
  simp only [cos_sub]
  rw [show u.1*cos u.2*(r*cos θ)+u.1*sin u.2*(r*sin θ)=
      (r*u.1)*(cos θ*cos u.2+sin θ*sin u.2) by ring]
  rw [mul_max_of_nonneg _ _ (mul_nonneg hr hu),mul_zero]

theorem gaussian_ordered {u v : Ray} (hu : 0 ≤ u.1) (hv : 0 ≤ v.1)
    (h : u.2 ≤ v.2) (span : v.2-u.2 ≤ π) : gaussianMoment u v = kernel u v := by
  unfold gaussianMoment
  rw [← integral_comp_polarCoord_symm]
  let f (r : ℝ) := r^3*exp (-(r^2)/2)
  let g (θ : ℝ) := (u.1*v.1/(2*π))*(relu (cos (θ-u.2))*relu (cos (θ-v.2)))
  have fg : (∫ z in (Ioi (0:ℝ)) ×ˢ Ioo (-π) π, f z.1*g z.2) = kernel u v := by
    rw [Measure.volume_eq_prod,setIntegral_prod_mul]
    change _ * (∫ θ in Ioo (-π) π, (u.1*v.1/(2*π))*(relu (cos (θ-u.2))*relu (cos (θ-v.2)))) = _
    rw [integral_const_mul,circle_integral h span,show (∫ r in Ioi (0:ℝ), f r) = 2 from radial_moment]
    unfold kernel
    rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]; ring
  rw [← fg]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  rintro ⟨r,θ⟩ hz
  change r • ((1/(2*π))*exp (-((r*cos θ)^2+(r*sin θ)^2)/2)*
    light u (r*cos θ,r*sin θ)*light v (r*cos θ,r*sin θ)) = f r*g θ
  have hr : 0 ≤ r := (show 0 < r from hz.1).le
  rw [light_polar hu _ _ hr,light_polar hv _ _ hr]
  have rs : (r*cos θ)^2+(r*sin θ)^2=r^2 := by
    nlinarith only [congrArg (fun a:ℝ => r^2*a) (Real.cos_sq_add_sin_sq θ)]
  rw [rs]
  simp only [f,g,smul_eq_mul]; ring

theorem gaussian_kernel {u v : Ray} (hu : 0 ≤ u.1) (hv : 0 ≤ v.1)
    (span : |u.2-v.2| ≤ π) : gaussianMoment u v = kernel u v := by
  rcases le_total u.2 v.2 with le|le
  · apply gaussian_ordered hu hv le; simpa [abs_of_nonpos (sub_nonpos.mpr le)] using span
  · rw [show gaussianMoment u v = gaussianMoment v u by
      unfold gaussianMoment; congr 1; ext z; ring]
    rw [gaussian_ordered hv hu le (by simpa [abs_of_nonneg (sub_nonneg.mpr le)] using span)]
    simp [kernel,abs_sub_comm v.2 u.2,mul_comm v.1 u.1]

end
end CurvatureRotation

end

section

namespace CurvatureRotation
noncomputable section
open Real Filter Topology MeasureTheory Finset

def density (z : ℝ × ℝ) := (1/(2*π))*exp (-(z.1^2+z.2^2)/2)
def momentIntegrand (u v : Ray) (z : ℝ × ℝ) := density z * light u z * light v z

theorem self_integrable {u : Ray} (hu : 0<u.1) : Integrable (momentIntegrand u u) := by
  by_contra hin
  have eq : gaussianMoment u u = 0 := integral_undef hin
  rw [gaussian_kernel hu.le hu.le (by simpa using pi_pos.le),self] at eq
  nlinarith [sq_pos_of_pos hu]

theorem cross_integrable {u v : Ray} (hu : 0<u.1) (hv : 0<v.1) :
    Integrable (momentIntegrand u v) := by
  apply ((self_integrable hu).add (self_integrable hv)).mono'
  · apply Continuous.aestronglyMeasurable
    unfold momentIntegrand density light relu
    fun_prop
  · apply ae_of_all; intro z
    have w : 0 ≤ density z := by unfold density; positivity
    have a : 0 ≤ light u z := le_max_left _ _
    have b : 0 ≤ light v z := le_max_left _ _
    simp only [momentIntegrand,Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg w a) b)]
    nlinarith only [mul_nonneg w (sq_nonneg (light u z-light v z)),mul_nonneg (mul_nonneg w a) b]

theorem square_integral {n} (v : Fin n → Ray) (c : Fin n → ℝ) (hv : ∀i, 0<(v i).1) :
    (∫ z, density z*(∑ i, c i*light (v i) z)^2) =
      ∑ i, ∑ j, (c i*c j)*gaussianMoment (v i) (v j) := by
  let f (i j : Fin n) (z : ℝ × ℝ) := (c i*c j) * momentIntegrand (v i) (v j) z
  have integr (i j : Fin n) : Integrable (f i j) := (cross_integrable (hv i) (hv j)).const_mul _
  have eq (z : ℝ × ℝ) : density z*(∑ i, c i*light (v i) z)^2 = ∑ i, ∑ j, f i j z := by
    simp only [pow_two,mul_sum,sum_mul]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    unfold f momentIntegrand; ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => integr i j)]
  apply sum_congr rfl; intro i _
  rw [integral_finsetSum _ (fun j _ => integr i j)]
  apply sum_congr rfl; intro j _
  exact integral_const_mul _ _

/-- Half the squared residual averaged against the standard planar Gaussian density. -/
def population (t : ℝ) :=
  (∫ z, density z*(light (x₁ t) z+light (x₂ t) z-light e₁ z-light e₂ z)^2)/2

theorem population_eq {t : ℝ} (ht : 0<t) : population t = loss t := by
  let v : Fin 4 → Ray := ![x₁ t, x₂ t, e₁, e₂]
  let c : Fin 4 → ℝ := ![1,1,-1,-1]
  have hv (i : Fin 4) : 0 < (v i).1 := by fin_cases i <;> first | exact radius_pos t | exact zero_lt_one
  have angles (i : Fin 4) : 0 ≤ (v i).2 ∧ (v i).2 ≤ π := by
    have a := (arctan_pos.mpr ht).le
    have b := arctan_lt_pi_div_two t
    fin_cases i <;> simp [v,x₁,x₂,e₁,e₂] <;> (try constructor) <;> linarith [pi_pos]
  have moments (i j : Fin 4) : gaussianMoment (v i) (v j) = kernel (v i) (v j) :=
    gaussian_kernel (hv i).le (hv j).le (abs_sub_le_iff.mpr ⟨by linarith [(angles i).2,(angles j).1],by linarith [(angles j).2,(angles i).1]⟩)
  have h := square_integral v c hv
  simp_rw [moments] at h
  have comm (u v : Ray) : kernel u v = kernel v u := by unfold kernel; rw [abs_sub_comm]; ring
  simp [Fin.sum_univ_succ,v,c] at h
  unfold population loss
  congr 1
  convert h using 1
  · congr 1; ext z; ring
  · rw [comm (x₂ t) (x₁ t),comm e₁ (x₁ t),comm e₁ (x₂ t),comm e₂ (x₁ t),comm e₂ (x₂ t),comm e₂ e₁]
    ring

theorem gaussian_curvature_counterexample (ε : ℝ) (he : 0 < ε) :
    ∃ t, 0<t ∧ t<ε ∧ coords (x₁ t) = (1,t) ∧ coords (x₂ t) = (-t,1) ∧
      deriv (deriv (fun z => population (t*(1+z)))) 0 < (1-1/π)*t^2 := by
  obtain ⟨t,ht,hε,h₁,h₂,h⟩ := arbitrarily_close ε he
  refine ⟨t,ht,hε,h₁,h₂,?_⟩
  have stay : ∀ᶠ z : ℝ in 𝓝 0, 0 < t*(1+z) := by
    have c : Continuous (fun z : ℝ => t*(1+z)) := by fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (by simpa using ht))
  have eq : (fun z => population (t*(1+z))) =ᶠ[𝓝 0] fun z => loss (t*(1+z)) :=
    stay.mono fun z hz => population_eq hz
  rwa [eq.deriv.deriv_eq]

end
end CurvatureRotation

end
