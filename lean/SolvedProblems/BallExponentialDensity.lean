module
public import SolvedProblems.BallBoxDensity
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
@[expose] public section
noncomputable section
namespace SharpBallBody
open Real MeasureTheory Set Filter Metric
open scoped Topology

def penalty (r : ℝ) := exp (max r 0)-1
def barriers {k : ℕ} (L : ℝ) (x : Coordinates k) := penalty (|x.1|-L)+penalty (‖x.2‖-1)
def softPotential {k : ℕ} (L : ℝ) (m : ℕ) (x : Coordinates k) := rawPotential x+(m+1:ℝ)*barriers L x
def softDensity {k : ℕ} (β L : ℝ) (m : ℕ) (x : Coordinates k) := (softPotential L m x)^(-β)
theorem penalty_nonneg (r : ℝ) : 0≤penalty r := sub_nonneg.mpr (Real.one_le_exp (le_max_right ..))
theorem penalty_zero {r : ℝ} : penalty r=0 ↔ r≤0 := by simp [penalty,sub_eq_zero,Real.exp_eq_one_iff]
theorem barriers_nonneg {k : ℕ} (L : ℝ) (x : Coordinates k) : 0≤barriers L x := add_nonneg (penalty_nonneg _) (penalty_nonneg _)
theorem barriers_zero {k : ℕ} (L : ℝ) (x : Coordinates k) : barriers L x=0 ↔ x∈box k L := by
  simp [barriers,add_eq_zero_iff_of_nonneg (penalty_nonneg _) (penalty_nonneg _),penalty_zero,box]
theorem soft_pos {k : ℕ} (L : ℝ) (m : ℕ) (x : Coordinates k) : 0<softPotential L m x :=
  add_pos_of_pos_of_nonneg (raw_pos _) (mul_nonneg (by positivity) (barriers_nonneg _ _))
theorem soft_cont {k : ℕ} (L : ℝ) (m : ℕ) : Continuous (@softPotential k L m) := by
  unfold softPotential rawPotential barriers penalty;fun_prop
theorem soft_density_cont {k : ℕ} (β L : ℝ) (m : ℕ) : Continuous (@softDensity k β L m) :=
  (soft_cont L m).rpow_const (fun x => Or.inl (soft_pos L m x).ne')
theorem soft_density_pos {k : ℕ} (β L : ℝ) (m : ℕ) (x : Coordinates k) : 0<softDensity β L m x :=
  Real.rpow_pos_of_pos (soft_pos _ _ _) _
theorem soft_even {k : ℕ} (β L : ℝ) (m : ℕ) (x : Coordinates k) : softDensity β L m (-x)=softDensity β L m x := by
  simp [softDensity,softPotential,barriers,rawPotential]

theorem penalty_comp_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E→ℝ}
    (h : ConvexOn ℝ univ f) (a : ℝ) : ConvexOn ℝ univ (fun x => penalty (f x-a)) := by
  have h0 : ConvexOn ℝ univ (fun x => max (f x-a) 0) := (h.add_const (-a)).sup (convexOn_const 0 convex_univ)
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv sum
  have hi := exp_le_exp.mpr (h0.2 (mem_univ x) (mem_univ y) hu hv sum)
  have ho := convexOn_exp.2 (mem_univ (max (f x-a) 0)) (mem_univ (max (f y-a) 0)) hu hv sum
  change exp (max (f (u • x+v • y)-a) 0)-1≤u*(exp (max (f x-a) 0)-1)+v*(exp (max (f y-a) 0)-1)
  simp only [smul_eq_mul] at hi ho
  linarith
theorem soft_convex (k : ℕ) (L : ℝ) (m : ℕ) : ConvexOn ℝ univ (@softPotential k L m) := by
  have fst : ConvexOn ℝ univ (fun x : Coordinates k => |x.1|) := by
    simpa [Function.comp_def] using (convexOn_norm (E:=ℝ) convex_univ).comp_linearMap (LinearMap.fst ℝ ℝ (Fin (k+1)→ℝ))
  exact (raw_convex k).add (ConvexOn.smul (show (0:ℝ)≤m+1 by positivity)
    ((penalty_comp_convex fst L).add (penalty_comp_convex (transverse_convex k) 1)))
theorem soft_power (k : ℕ) {β : ℝ} (βp : 0<β) (L : ℝ) (m : ℕ) :
    ConvexOn ℝ univ (fun x : Coordinates k => (softDensity β L m x)^(-(1/β))) := by
  apply (soft_convex k L m).congr;intro x hx
  simp only [softDensity,←Real.rpow_mul (soft_pos L m x).le,show (-β)*(-(1/β))=1 by field_simp,Real.rpow_one]
theorem soft_growth {k : ℕ} {L : ℝ} (hL : 1≤L) (m : ℕ) (x : Coordinates k) :
    exp (‖x‖-L)≤softPotential L m x := by
  have raw : 1≤rawPotential x := le_add_of_nonneg_right (abs_nonneg _)
  have B := barriers_nonneg L x
  have low : 1+barriers L x≤softPotential L m x := by unfold softPotential;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) B]
  apply le_trans _ low
  change exp (max |x.1| ‖x.2‖-L)≤_
  rcases le_total |x.1| ‖x.2‖ with a|a
  · rw [max_eq_right a]
    have hi := exp_le_exp.mpr (le_trans (sub_le_sub_left hL _) (le_max_left (‖x.2‖-1) 0))
    unfold barriers penalty
    linarith [penalty_nonneg (|x.1|-L),show 0≤exp (max (|x.1|-L) 0)-1 from penalty_nonneg _]
  · rw [max_eq_left a]
    have hi := exp_le_exp.mpr (le_max_left (|x.1|-L) 0)
    unfold barriers penalty
    linarith [show 0≤exp (max (‖x.2‖-1) 0)-1 from penalty_nonneg _]

theorem soft_domination {k : ℕ} {β L : ℝ} (βp : 0<β) (hL : 1≤L) (m : ℕ) (x : Coordinates k) :
    softDensity β L m x≤exp (β*L)*exp (-β*‖x‖) := by
  have q := Real.rpow_le_rpow_of_nonpos (exp_pos _) (soft_growth hL m x) (neg_nonpos.mpr βp.le)
  refine q.trans_eq ?_;rw [←Real.exp_mul,←Real.exp_add];congr 1;ring
theorem soft_mass (k : ℕ) {β L : ℝ} (βp : 0<β) (hL : 1≤L) (m : ℕ) :
    Integrable (@softDensity k β L m) ∧ 0<∫ x : Coordinates k,softDensity β L m x := by
  letI : (volume : Measure (Coordinates k)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have expInt : Integrable (fun x : Coordinates k => exp (-β*‖x‖)) := by
    apply (integrable_fun_norm_addHaar volume (f := fun r => exp (-β*r))).2
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=((Module.finrank ℝ (Coordinates k)-1 : ℕ):ℝ)) (p:=1) (b:=β)
      (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _)) zero_lt_one βp
    simpa only [rpow_natCast,rpow_one,smul_eq_mul] using H
  have intg := (expInt.const_mul (exp (β*L))).mono' (soft_density_cont β L m).aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (soft_density_pos β L m x).le];exact soft_domination βp hL m x))
  refine ⟨intg,(integral_pos_iff_support_of_nonneg (fun x => (soft_density_pos _ _ _ x).le) intg).mpr ?_⟩
  rw [show Function.support (@softDensity k β L m)=univ from Set.eq_univ_of_forall (fun x => (soft_density_pos ..).ne')]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)
end SharpBallBody
