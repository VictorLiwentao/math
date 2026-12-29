module
public import SolvedProblems.FiniteMomentTransport
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace FiniteMomentLaw.Higher
open MeasureTheory Set Metric Filter FiniteMomentHalfspace FiniteMomentRadon
open scoped ContDiff Topology

abbrev Y (n : ℕ) := Fin n → ℝ
abbrev X (n : ℕ) := Plane × Y n
abbrev U (n : ℕ) := X n →L[ℝ] ℝ
variable {n : ℕ}

def aux (k : ℕ) (y : Y n) := ∏ i, marginal k (y i)

/-- The extra coordinates have independent symmetric marginal densities with
finite moments through order k. -/
def base (k : ℕ) (x : X n) := baseline k x.1 * aux k x.2

lemma aux_moment (k : ℕ) (a : Fin n → ℕ) (h : ∀ i, a i ≤ k) :
    Integrable (fun y : Y n => (∏ i, (y i)^(a i)) * aux k y) := by
  unfold aux
  simp_rw [←Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (μ:=fun _ => volume) (f:=fun i t => t^(a i)*marginal k t)
    (fun i => marginal_moment _ _ (h i))

lemma aux_integrable (k : ℕ) : Integrable (aux (n:=n) k) := by
  simpa using aux_moment k (fun _ : Fin n => 0) (fun _ => Nat.zero_le _)

lemma aux_one (k : ℕ) : ∫ y : Y n, aux k y = 1 := by
  unfold aux
  rw [integral_fintype_prod_volume_eq_pow (marginal k),marginal_integrates,one_pow]

lemma aux_pos (k : ℕ) (y : Y n) : 0 < aux k y := Finset.prod_pos fun _ _ => marginal_pos k _

lemma aux_smooth (k : ℕ) : ContDiff ℝ ∞ (aux (n:=n) k) := by
  have hc : ContDiff ℝ ∞ (marginal k) := (FiniteMomentLaw.kernel_smooth k).div_const _
  unfold aux
  fun_prop

lemma base_i (k : ℕ) : Integrable (base (n:=n) k) :=
  (baseline_integrable k).mul_prod (aux_integrable k)

lemma base_one (k : ℕ) : ∫ x : X n, base k x = 1 := by
  unfold base
  rw [Measure.volume_eq_prod,integral_prod_mul,aux_one,baseline_integrates,mul_one]

lemma base_pos (k : ℕ) (x : X n) : 0 < base k x :=
  mul_pos (positive_baseline k _) (aux_pos k _)

def cut (u : U n) (s : ℝ) := {x : X n | u x ≤ s}
def mass (f : X n → ℝ) (u : U n) (s : ℝ) := ∫ x in cut u s, f x

lemma cut_meas (u : U n) (s : ℝ) : MeasurableSet (cut u s) :=
  measurableSet_le u.continuous.measurable measurable_const

lemma null (u : U n) (h : ‖u‖ = 1) : ∀ᵐ x : X n, u x ≠ 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure (X n)) := by
    unfold X Plane
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
    infer_instance
  apply ae_iff.mpr
  simp only [not_not]
  apply Measure.addHaar_submodule volume (LinearMap.ker u.toLinearMap)
  intro eq
  have hu : u = 0 := by
    apply ContinuousLinearMap.ext; intro x
    change x ∈ LinearMap.ker u.toLinearMap
    rw [eq]; trivial
  simp [hu] at h

def ex : X n := ((1,0),0)
def ey : X n := ((0,1),0)

lemma linear_split (u : U n) (p : Plane) (y : Y n) :
    u (p,y) = u ex * p.1 + u ey * p.2 + u (0,y) := by
  have eq : (p,y) = p.1 • (ex : X n) + p.2 • ey + (0,y) := by ext <;> simp [ex,ey]
  rw [eq,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm p.1,mul_comm p.2]

/-- Swap the first two coordinates and negate all others. Where the sum of the
first two coefficients vanishes this preserves the baseline and reverses the cut. -/
lemma bisect (k : ℕ) (u : U n) (h : ‖u‖ = 1) (hz : u ex + u ey = 0) :
    mass (base k) u 0 = 1/2 := by
  let D := cut u 0
  let f := base (n:=n) k
  let T := fun x : X n => (x.1.swap,-x.2)
  have mp : MeasurePreserving T volume volume := by
    exact (Measure.measurePreserving_swap).prod (Measure.measurePreserving_neg volume)
  have emb : MeasurableEmbedding T :=
    ((Homeomorph.prodComm ℝ ℝ).prodCongr (Homeomorph.neg (Y n))).measurableEmbedding
  have hf (x) : f (T x) = f x := by simp [f,T,base,baseline_swap,aux,marginal,kernel]
  have hu (x) : u (T x) = -u x := by
    rcases x with ⟨p,y⟩
    have z : u (0,-y) = -u (0,y) := by simpa using u.map_neg (0,y)
    dsimp [T]
    rw [linear_split,linear_split u p,z]
    simp only [Prod.fst_swap,Prod.snd_swap]
    nlinarith [congrArg (fun r => r*p.1) hz,congrArg (fun r => r*p.2) hz]
  have dm : MeasurableSet D := cut_meas _ _
  have eq : (∫ x in D, f x) = ∫ x in Dᶜ, f x := by
    rw [←integral_indicator dm,←integral_indicator dm.compl,←mp.integral_comp emb]
    apply integral_congr_ae
    filter_upwards [null u h] with x hx
    have iff : T x ∈ D ↔ x ∈ Dᶜ := by
      change u (T x) ≤ 0 ↔ ¬u x ≤ 0
      rw [hu,neg_nonpos,not_le]
      exact ⟨fun a => lt_of_le_of_ne a (Ne.symm hx),fun a => a.le⟩
    by_cases hm : x ∈ Dᶜ
    · rw [indicator_of_mem (iff.mpr hm),indicator_of_mem hm,hf]
    · rw [indicator_of_notMem (mt iff.mp hm),indicator_of_notMem hm]
  have a := integral_add_compl dm (base_i (n:=n) k)
  change (∫ x in D, f x) + (∫ x in Dᶜ, f x) = ∫ x, base k x at a
  rw [base_one,←eq] at a
  change (∫ x in D, f x) = _
  linarith

/-- Compactness of the dual unit sphere gives one margin for all dimensions of
the tilt in the auxiliary coordinates, with n and k fixed. A contrary sequence
would converge along a subsequence to a bisector. The limiting hyperplane
is Lebesgue null, so dominated convergence applies to the cut indicators. -/
lemma uniform_margin (n k : ℕ) : ∃ r > (0 : ℝ), ∀ (u : U n) (s : ℝ),
    ‖u‖ = 1 → |u ex + u ey| ≤ r → |s| ≤ r →
      5/12 + 2*(1/48) ≤ mass (base k) u s := by
  by_contra! h
  let r (i : ℕ) := (1:ℝ)/(i+1)
  choose u s hu ha hb bad using fun i => h (r i) (by unfold r; positivity)
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_sphere (0:U n) 1).tendsto_subseq
    (x:=u) (fun i => by simpa using hu i)
  have hv' : ‖v‖ = 1 := by simpa using hv
  have hr : Tendsto (r ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hs : Tendsto (s ∘ φ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun i => by simpa using hb (φ i)) hr)
  have ht (x : X n) : Tendsto (fun i => u (φ i) x) atTop (𝓝 (v x)) :=
    (show Continuous (fun w : U n => w x) by fun_prop).continuousAt.tendsto.comp hlim
  have hz : v ex + v ey = 0 := by
    have lim := (((ht ex).add (ht ey))).abs
    exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' lim hr (fun i => ha (φ i))) (abs_nonneg _))
  have lim : Tendsto (fun i => mass (base k) (u (φ i)) (s (φ i))) atTop (𝓝 (mass (base k) v 0)) := by
    unfold mass
    simp_rw [←integral_indicator (cut_meas _ _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖base k x‖)
      (.of_forall fun i => (base_i k).aestronglyMeasurable.indicator (cut_meas _ _))
      (.of_forall fun i => ae_of_all _ fun x => norm_indicator_le_norm_self _ x)
      (base_i k).norm ?_
    filter_upwards [null v hv'] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · filter_upwards [(ht x).eventually_lt hs hlt] with i hi
      have m : x ∈ cut (u (φ i)) (s (φ i)) := hi.le
      simp [m,show x ∈ cut v 0 from hlt.le]
    · filter_upwards [hs.eventually_lt (ht x) hgt] with i hi
      have m : x ∉ cut (u (φ i)) (s (φ i)) := not_le.mpr hi
      simp [m,show x ∉ cut v 0 from not_le.mpr hgt]
  rw [bisect k v hv' hz] at lim
  have hle := le_of_tendsto' lim (fun i => (bad (φ i)).le)
  norm_num at hle

end FiniteMomentLaw.Higher
