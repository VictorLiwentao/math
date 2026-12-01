module

public import SolvedProblems.MadimanMoment
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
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
