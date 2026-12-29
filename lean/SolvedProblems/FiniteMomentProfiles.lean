module
public import SolvedProblems.FiniteMomentDepthNonuniqueness
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace FiniteMomentLaw
open MeasureTheory Set Metric Filter FiniteMomentHalfspace FiniteMomentRadon
open scoped ContDiff SchwartzMap Topology

/-- The coordinates start at zero. -/
abbrev Parameter := ℕ → Set.Icc (-1 : ℝ) 1

def origin : Parameter := fun _ => ⟨0, by constructor <;> norm_num⟩

lemma param_bound (z : Parameter) (i : ℕ) : |(z i : ℝ)| ≤ 1 := abs_le.mpr (z i).property

section Profiles

/-- Translate an offset test to make the specified derivative nonzero at zero. -/
lemma offset_test (m : ℕ) {δ : ℝ} (d : 0 < δ) :
    ∃ b : 𝓢(ℝ,ℂ), HasCompactSupport (b : ℝ → ℂ) ∧
      (∀ s, iteratedDeriv m (b : ℝ → ℂ) s ≠ 0 → |s| < δ) ∧
      iteratedDeriv m (b : ℝ → ℂ) 0 ≠ 0 := by
  obtain ⟨b,bc,cb,bsup⟩ := bump_in 0 (δ/2) (by positivity)
  have out : δ ∉ tsupport (b : ℝ → ℂ) := by
    intro h
    have h' := bsup h
    simp only [mem_ofPred_eq, sub_zero, abs_of_pos d] at h'
    linarith
  obtain ⟨s,hs⟩ := deriv_nonzero b (c := 0) (by simp [bc]) out m
  have bound (t : ℝ) (ht : iteratedDeriv m (b : ℝ → ℂ) t ≠ 0) : |t| < δ/2 := by
    simpa using bsup (deriv_support m (subset_tsupport _ ht))
  have hc : HasCompactSupport (fun x => b (x+s)) := cb.comp_homeomorph (Homeomorph.addRight s)
  have sm : ContDiff ℝ ∞ (fun x => b (x+s)) :=
    (b.smooth ⊤).comp (contDiff_id.add contDiff_const)
  refine ⟨hc.toSchwartzMap sm, hc, ?_, ?_⟩
  · intro t
    change iteratedDeriv m (fun x => b (x+s)) t ≠ 0 → _
    rw [iteratedDeriv_comp_add_const]
    intro ht
    have h1 := abs_lt.mp (bound _ ht)
    have h2 := abs_lt.mp (bound _ hs)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · change iteratedDeriv m (fun x => b (x+s)) 0 ≠ 0
    simpa only [iteratedDeriv_comp_add_const, zero_add] using hs

lemma positive_component {u : ℂ} (hu : u ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℝ, ‖L‖ = 1 ∧ 0 < L u := by
  have h : ∃ L : ℂ →L[ℝ] ℝ, ‖L‖ = 1 ∧ L u ≠ 0 := by
    by_cases he : u.re = 0
    · exact ⟨Complex.imCLM, Complex.imCLM_norm,
        fun e => hu (Complex.ext he (by simpa using e))⟩
    · exact ⟨Complex.reCLM, Complex.reCLM_norm, he⟩
  obtain ⟨L,hL,hne⟩ := h
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨-L, by simp [hL], by simpa using h⟩
  · exact ⟨L,hL,h⟩

/-- Infinitely many distinguished slopes. Each angular bump vanishes on
all the other distinguished slopes. The first is the baseline bisector. -/
lemma angular_tests {δ : ℝ} (d : 0 < δ) :
    ∃ (t : ℕ → ℝ) (a : ℕ → 𝓢(ℝ,ℂ)), t 0 = -1 ∧
      ∀ i, HasCompactSupport (a i : ℝ → ℂ) ∧
        (∀ u, a i u ≠ 0 → |u + 1| < δ ∧ |u| ≤ 2) ∧ a i (t i) = 1 ∧
        ∀ j, i ≠ j → a i (t j) = 0 := by
  let r := min (δ/2) (1/4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  let w (i : ℕ) := r * (1/2 : ℝ)^i
  let t (i : ℕ) := -1 + r - w i
  have wp (i) : 0 < w i := by unfold w; positivity
  have wb (i) : w i ≤ r := mul_le_of_le_one_right hr.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have step {i j : ℕ} (h : i < j) : w j ≤ w i/2 := by
    unfold w
    have h' := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h
    rw [pow_succ] at h'
    linarith [mul_le_mul_of_nonneg_left h' hr.le]
  choose a ha ca sup using fun i => bump_in (t i) (w i/4) (by have := wp i; positivity)
  have ne (i u) (hn : a i u ≠ 0) : |u-t i| < w i/4 := sup i (subset_tsupport _ hn)
  refine ⟨t, a, by simp [t,w], fun i => ⟨ca i, ?_, ha i, ?_⟩⟩
  · intro u hu
    have h := abs_lt.mp (ne i u hu)
    unfold t at h
    have h1 : r ≤ δ / 2 := min_le_left ..
    have h2 : r ≤ 1 / 4 := min_le_right ..
    rw [abs_lt, abs_le]
    constructor <;> constructor <;> linarith [wp i, wb i]
  · intro j hij
    by_contra h
    have h' := abs_lt.mp (ne i (t j) h)
    unfold t at h'
    rcases lt_or_gt_of_ne hij with h | h <;> linarith [step h, wp i, wp j]

end Profiles

/-- A smooth signed density whose low moments vanish and whose nonzero
halfspace masses can occur only strictly above the depth ceiling. -/
structure Silent (k : ℕ) (g : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  moments : ∀ i j, i+j ≤ k → Integrable (fun x => monomial i j x * g x) ∧
    ∫ x, monomial i j x * g x = 0
  inactive : ∀ u p : Plane, (∫ x in half u p, g x) ≠ 0 →
    5/12 + 2*(1/48) ≤ (densityLaw (baseline k)).real (half u p)

lemma Silent.integrable {k : ℕ} {g : Plane → ℝ} (h : Silent k g) : Integrable g := by
  simpa [monomial] using (h.moments 0 0 (by omega)).1

lemma Silent.zero {k : ℕ} {g : Plane → ℝ} (h : Silent k g) : ∫ x, g x = 0 := by
  simpa [monomial] using (h.moments 0 0 (by omega)).2

/-- Quantitative support of planar halfspace perturbations. -/
def Controlled (r : ℝ) (g : Plane → ℝ) :=
  ∀ a b s : ℝ, |a| ≤ 1 → (∫ p in {p : Plane | a*p.1+b*p.2 ≤ s}, g p) ≠ 0 →
    |a+b| ≤ r ∧ |s| ≤ r

lemma controlled {g : Plane → ℝ} {r : ℝ}
    (vert : ∀ S : Set ℝ, MeasurableSet S → (∫ p in {p : Plane | p.2∈S},g p)=0)
    (active : ∀ t s : ℝ, ((∫ p in {p : Plane | p.1+t*p.2≤s},g p)≠0 ∨
      (∫ p in {p : Plane | s≤p.1+t*p.2},g p)≠0) → |t+1|<r ∧ |s|<r) :
    Controlled r g := by
  intro a b s ha nz
  by_cases h : a = 0
  · apply False.elim; apply nz
    simpa [h] using vert {y : ℝ | b*y ≤ s} (measurableSet_le (by fun_prop) measurable_const)
  have e (p : Plane) : a*p.1+b*p.2 = a*(p.1+b/a*p.2) := by field_simp
  have hh : |b/a+1| < r ∧ |s/a| < r := by
    apply active
    rcases lt_or_gt_of_ne h with hn | hp
    · right; simp_rw [div_le_iff_of_neg hn, mul_comm (_+_) a, ←e]; exact nz
    · left; simp_rw [le_div_iff₀ hp,mul_comm (_+_) a,←e]; exact nz
  have q (x : ℝ) (hx : |x| < r) : |x*a| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hx.le
  simpa only [add_mul,div_mul_cancel₀ _ h,one_mul,add_comm b a] using
    And.intro (q _ hh.1) (q _ hh.2)

/-- One prescribed angular profile. Retain the exact cumulative formula
when taking the real component of the complex ridge. -/
lemma prescribed_profile (k : ℕ) {δ : ℝ}
    (margin : ∀ t s : ℝ, |t+1|<δ → |s|<δ →
      5/12+2*(1/48) < (densityLaw (baseline k)).real (lowerCut (t,s)) ∧
      5/12+2*(1/48) < (densityLaw (baseline k)).real (upperCut (t,s)))
    (a b : 𝓢(ℝ,ℂ)) (ca : HasCompactSupport (a : ℝ → ℂ)) (cb : HasCompactSupport (b : ℝ → ℂ))
    (ha : ∀ t, a t ≠ 0 → |t + 1| < δ ∧ |t| ≤ 2)
    (n m : ℕ) (hn : n = 4*(k+2)) (hm : 2*n = m+1)
    (hb : ∀ s, iteratedDeriv m (b : ℝ → ℂ) s ≠ 0 → |s| < δ)
    (L : ℂ →L[ℝ] ℝ) (l1 : ‖L‖ = 1) :
    ∃ (g : Plane → ℝ) (R : ℝ), 0 < R ∧ (∀ p, |g p| ≤ R * baseline k p) ∧
      Silent k g ∧ Controlled δ g ∧ ∀ t s, ∫ p in lowerCut (t,s), g p =
        L (a t * iteratedDeriv m (b : ℝ → ℂ) s) := by
  obtain ⟨h,sh,ih,⟨C,bnd⟩,proj,vert⟩ := ridge_witness a b ca (fun t h => (ha t h).2) n (by omega)
  have ms (i j : ℕ) (q : i+j≤k) := decay_moment sh.continuous bnd i j (by omega)
  let g := fun p => L (h p)
  have lower (t s : ℝ) : (∫ p in lowerCut (t,s), g p) =
      L (a t * iteratedDeriv m (b : ℝ → ℂ) s) := by
    change (∫ p in {p : Plane | p.1 + t*p.2 ∈ Iic s}, L (h p)) = _
    rw [L.integral_comp_comm ih.integrableOn, cutIntegral h ih _ measurableSet_Iic t]
    simp_rw [proj, integral_const_mul]
    rw [diffmap_coe, hm, (cumulative_derivative b cb m s).1]
  have upper (t s : ℝ) : (∫ p in upperCut (t,s), g p) =
      L (a t * -iteratedDeriv m (b : ℝ → ℂ) s) := by
    change (∫ p in {p : Plane | p.1 + t*p.2 ∈ Ici s}, L (h p)) = _
    rw [L.integral_comp_comm ih.integrableOn, cutIntegral h ih _ measurableSet_Ici t]
    simp_rw [proj, integral_const_mul]
    rw [diffmap_coe, hm, (cumulative_derivative b cb m s).2]
  obtain ⟨c,cp,low⟩ := baseline_lower k
  refine ⟨g, (|C|+1)/c, by positivity, ?_, ⟨L.contDiff.comp sh, ?_, ?_⟩, ?_, lower⟩
  · intro p
    have hL := L.le_opNorm (h p)
    rw [l1, one_mul, Real.norm_eq_abs] at hL
    have dec : (1+‖p‖)^n * |g p| ≤ |C|+1 :=
      ((mul_le_mul_of_nonneg_left hL (by positivity)).trans (bnd p)).trans
        (by linarith [le_abs_self C])
    rw [← hn] at low
    calc
      _ ≤ (|C|+1)/(1+‖p‖)^n :=
        (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using dec)
      _ = ((|C|+1)/c)*(c/(1+‖p‖)^n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (low p) (by positivity)
  · intro i j q
    have z := L.integrable_comp (ms i j q)
    refine ⟨by simpa only [monomial,g,Function.comp_def,←Complex.real_smul,map_smul,
      smul_eq_mul] using z, ?_⟩
    apply real_moments_cancel k L ms _ i j q
    intro t ht v
    have z : a t=0 := by by_contra! u; linarith [(ha t u).2,le_abs_self t]
    simp [proj,z]
  · apply localized_mass k margin
    · intro S hS
      change (∫ p in _, L (h p)) = _
      rw [L.integral_comp_comm ih.integrableOn, vertical_cutIntegral h ih S hS vert, map_zero]
    · intro t s nz
      change (∫ p in lowerCut (t,s), g p) ≠ 0 ∨ (∫ p in upperCut (t,s), g p) ≠ 0 at nz
      rw [lower, upper] at nz
      exact ⟨(ha t (by intro e; simp [e] at nz)).1, hb s (by intro e; simp [e] at nz)⟩

  · apply controlled
    · intro S hS
      change (∫ p in _, L (h p)) = _
      rw [L.integral_comp_comm ih.integrableOn, vertical_cutIntegral h ih S hS vert, map_zero]
    · intro t s nz
      change (∫ p in lowerCut (t,s), g p) ≠ 0 ∨ (∫ p in upperCut (t,s), g p) ≠ 0 at nz
      rw [lower, upper] at nz
      exact ⟨(ha t (by intro e; simp [e] at nz)).1, hb s (by intro e; simp [e] at nz)⟩

lemma separating_profiles (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (t : ℕ → ℝ) (g : ℕ → Plane → ℝ) (R : ℕ → ℝ) (c : ℝ),
      t 0 = -1 ∧ 0 < c ∧ ∀ i, 0 < R i ∧ (∀ p, |g i p| ≤ R i * baseline k p) ∧
        Silent k (g i) ∧ Controlled r (g i) ∧ ∀ j, (∫ p in lowerCut (t j,0), g i p) = if i = j then c else 0 := by
  obtain ⟨δ,d0,mar⟩ := inactive_rectangle k
  have d : 0 < min δ r := lt_min d0 hr
  have margin := fun t s (ht : |t+1| < min δ r) (hs : |s| < min δ r) =>
    mar t s (lt_min_iff.mp ht).1 (lt_min_iff.mp hs).1
  obtain ⟨t,a,ht,h⟩ := angular_tests d
  let n := 4*(k+2)
  let m := 2*n-1
  obtain ⟨b,cb,hb,h0⟩ := offset_test m d
  obtain ⟨L,hL,hc⟩ := positive_component h0
  choose g R hg using fun i => prescribed_profile k margin (a i) b (h i).1 cb (h i).2.1
    n m rfl (by unfold m n; omega) hb L hL
  refine ⟨t,g,R,_,ht,hc,fun i => ⟨(hg i).1,(hg i).2.1,(hg i).2.2.1,?_,?_⟩⟩
  · intro a b s ha nz
    have hh := (hg i).2.2.2.1 a b s ha nz
    exact ⟨hh.1.trans (min_le_right _ _),hh.2.trans (min_le_right _ _)⟩
  intro j
  rw [(hg i).2.2.2.2]
  by_cases hij : i = j
  · subst j
    simp [(h i).2.2.1]
  · simp [hij, (h i).2.2.2 j hij]

section SmoothSeries

/-- Cutoffs are used only to establish local smoothness. The signed
densities themselves are never truncated. -/
def window (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨n+1,n+2,by positivity,by linarith⟩

def allowance (e : ℝ) (n : ℕ) : ℝ := e/2/2^n

lemma allowance_sum (e : ℝ) : HasSum (allowance e) e := hasSum_geometric_two' e

lemma allowance_pos {e : ℝ} (he : 0 < e) (n : ℕ) : 0 < allowance e n := by
  unfold allowance
  positivity

lemma scale_window (n : ℕ) (g : Plane → ℝ) (h : ContDiff ℝ ∞ g)
    {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ r*R ≤ a ∧ ∀ i ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ i (r • ((window n : Plane → ℝ) * g)) x‖ ≤ a := by
  let f := (window n : Plane → ℝ) * g
  have hs : ContDiff ℝ ∞ f := (window n).contDiff.mul h
  have hc : HasCompactSupport f := (window n).hasCompactSupport.mul_right
  have hb : ∀ i : ℕ, ∃ B, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
    intro i
    have h' : BddAbove (Set.range fun x => ‖iteratedFDeriv ℝ i f x‖) :=
      (hs.continuous_iteratedFDeriv (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
        ((hc.iteratedFDeriv i).comp_left norm_zero)
    obtain ⟨B,hB⟩ := h'
    exact ⟨B, fun x => hB (Set.mem_range_self x)⟩
  choose B hB using hb
  let M := max (((Finset.range (n+1)).image B).max' (by simp)) R
  have hRM : R ≤ M := le_max_right _ _
  have hM := lt_of_lt_of_le hR hRM
  have hbound (i) (hi : i ≤ n) : B i ≤ M := by
    refine le_trans ?_ (le_max_left _ _)
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem B (Finset.mem_range.mpr (by omega)))
  have small : a/M*M = a := div_mul_cancel₀ _ hM.ne'
  refine ⟨a / M, by positivity, (mul_le_mul_of_nonneg_left hRM (by positivity)).trans_eq small, ?_⟩
  intro i hi x
  change ‖iteratedFDeriv ℝ i ((a/M) • f) x‖ ≤ a
  rw [iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (mod_cast le_top)), norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((hB i x).trans (hbound i hi)) (by positivity)).trans_eq small

/-- Cut off on expanding balls. On a neighborhood of any fixed point, only
finitely many terms differ from their cutoffs. This gives local smoothness
without needing uniform global bounds on derivatives of the ridge witnesses. -/
lemma smooth_series {e : ℝ} (g : ℕ → Plane → ℝ) (r : ℕ → ℝ)
    (hg : ∀ n, ContDiff ℝ ∞ (g n))
    (h : ∀ n, ∀ i ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ i (r n • ((window n : Plane → ℝ) * g n)) x‖ ≤ allowance e n)
    (z : Parameter) (hs : ∀ x, Summable fun n => (z n : ℝ) * r n * g n x) :
    ContDiff ℝ ∞ (fun x => ∑' n, (z n : ℝ) * r n * g n x) := by
  let v (n : ℕ) := r n • ((window n : Plane → ℝ) * g n)
  let u (n : ℕ) := (z n : ℝ) • v n
  have hv (n) : ContDiff ℝ ∞ (v n) :=
    ((window n).contDiff.mul (hg n)).const_smul (r n)
  have hu (n) : ContDiff ℝ ∞ (u n) := (hv n).const_smul (z n : ℝ)
  have bd (n i : ℕ) (hi : i ≤ n) (x : Plane) :
      ‖iteratedFDeriv ℝ i (u n) x‖ ≤ allowance e n := by
    unfold u
    rw [iteratedFDeriv_const_smul_apply ((hv n).contDiffAt.of_le (mod_cast le_top)),
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (param_bound z n)).trans (h n i hi x)
  have sm : ContDiff ℝ ∞ fun x => ∑' n, u n x := by
    refine contDiff_tsum_of_eventually hu (fun _ _ => (allowance_sum e).summable) ?_
    intro i _
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_ge_atTop i).mono fun n hn => bd n i hn
  have su (x) : Summable fun n => u n x :=
    (allowance_sum e).summable.of_norm_bounded (fun n => by
      simpa only [norm_iteratedFDeriv_zero] using bd n 0 (Nat.zero_le _) x)
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  let w n := fun y => (z n : ℝ) * r n * g n y - u n y
  have hw : ContDiff ℝ ∞ (fun y => ∑ i ∈ Finset.range N, w i y) :=
    ContDiff.sum (fun i _ => (contDiff_const.mul (hg i)).sub (hu i))
  refine (hw.add sm).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually_lt
    (g := fun _ : Plane => (N : ℝ)) continuousAt_const hN] with y hy
  have eq : ∑' n, w n y = ∑ i ∈ Finset.range N, w i y := by
    apply tsum_eq_sum
    intro i hi
    have hNi : N ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
    have hwin : window i y = 1 := by
      apply (window i).one_of_mem_closedBall
      rw [mem_closedBall, dist_zero_right]
      change ‖y‖ ≤ (i : ℝ) + 1
      linarith [show (N : ℝ) ≤ i by exact_mod_cast hNi]
    simp only [w,u,v,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,hwin]
    ring
  change _ = (∑ i ∈ Finset.range N, w i y) + ∑' n, u n y
  rw [← eq]
  exact (sub_add_cancel _ _).symm.trans (congrArg (· + ∑' n, u n y)
    ((hs y).tsum_sub (su y)).symm)

end SmoothSeries

lemma Silent.scale {k : ℕ} {g : Plane → ℝ} (h : Silent k g) (a : ℝ) :
    Silent k (fun p => a * g p) where
  smooth := contDiff_const.mul h.smooth
  moments := by
    intro i j hij
    obtain ⟨hi,hz⟩ := h.moments i j hij
    simp_rw [mul_left_comm (monomial i j _) a, integral_const_mul, hz, mul_zero]
    exact ⟨hi.const_mul _, trivial⟩
  inactive := by
    intro u p
    rw [integral_const_mul]
    exact fun h' => h.inactive u p (right_ne_zero_of_mul h')

/-- The normalized family, with a summable common majorant. -/
structure Profiles (k : ℕ) (e : ℝ) where
  slope : ℕ → ℝ
  first : slope 0 = -1
  g : ℕ → Plane → ℝ
  silent : ∀ n, Silent k (g n)
  bound : ∀ n x, |g n x| ≤ allowance e n * baseline k x
  gain : ℕ → ℝ
  pos : ∀ n, 0 < gain n
  cut : ∀ i j, (∫ x in lowerCut (slope j, 0), g i x) = if i = j then gain i else 0
  smooth : ∀ z : Parameter, ContDiff ℝ ∞ (fun x => ∑' n, (z n : ℝ) * g n x)

/-- The angular profile and offset test can be confined to an arbitrarily small
rectangle. This freedom is used again when introducing additional coordinates. -/
lemma profiles_controlled (k : ℕ) {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) :
    ∃ P : Profiles k e, ∀ i, Controlled ρ (P.g i) := by
  obtain ⟨t,g,R,c,ht,hc,h⟩ := separating_profiles k hρ
  choose r hr using fun n => scale_window n (g n) (h n).2.2.1.smooth (h n).1 (allowance_pos he n)
  have bound (i x) : |r i * g i x| ≤ allowance e i * baseline k x := by
    rw [abs_mul, abs_of_pos (hr i).1]
    calc
      _ ≤ r i * (R i * baseline k x) :=
        mul_le_mul_of_nonneg_left ((h i).2.1 x) (hr i).1.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hr i).2.1 (positive_baseline k x).le
  refine ⟨⟨t,ht,fun i x => r i * g i x,fun i => (h i).2.2.1.scale (r i),
    bound, fun i => r i*c, fun i => mul_pos (hr i).1 hc, ?_, ?_⟩,?_⟩
  · intro i j
    rw [integral_const_mul, (h i).2.2.2.2]
    split <;> simp
  · intro z
    simp_rw [← mul_assoc]
    refine smooth_series g r (fun n => (h n).2.2.1.smooth) (fun n => (hr n).2.2) z ?_
    intro x
    refine ((allowance_sum e).summable.mul_right (baseline k x)).of_norm_bounded fun i => ?_
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (param_bound z i)).trans (bound i x)

  · intro i a b s ha nz
    change (∫ p in {p : Plane | a*p.1+b*p.2 ≤ s}, r i*g i p) ≠ 0 at nz
    rw [integral_const_mul] at nz
    exact (h i).2.2.2.1 a b s ha (right_ne_zero_of_mul nz)

lemma profiles_exist (k : ℕ) {e : ℝ} (he : 0 < e) : Nonempty (Profiles k e) := by
  obtain ⟨P,_⟩ := profiles_controlled k he (by norm_num : (0:ℝ)<1)
  exact ⟨P⟩

namespace Profiles
variable {k : ℕ} {e : ℝ} (P : Profiles k e)

def delta (z : Parameter) (x : Plane) := ∑' n, (z n : ℝ) * P.g n x

def density (z : Parameter) (x : Plane) := baseline k x + P.delta z x

lemma term_bound (z : Parameter) (x : Plane) (n : ℕ) :
    ‖(z n : ℝ) * P.g n x‖ ≤ allowance e n * baseline k x := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (param_bound z n)).trans (P.bound n x)

lemma summable_terms (z : Parameter) (x : Plane) :
    Summable (fun n => (z n : ℝ) * P.g n x) :=
  ((allowance_sum e).summable.mul_right (baseline k x)).of_norm_bounded (P.term_bound z x)

lemma delta_bound (z : Parameter) (x : Plane) : |P.delta z x| ≤ e * baseline k x := by
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (P.summable_terms z x).norm).trans ?_
  exact ((P.summable_terms z x).norm.tsum_le_tsum (P.term_bound z x)
    ((allowance_sum e).summable.mul_right _)).trans_eq ((allowance_sum e).mul_right _).tsum_eq

lemma density_smooth (z : Parameter) : ContDiff ℝ ∞ (P.density z) :=
  (smooth_baseline k).add (P.smooth z)

lemma density_pos (he : e ≤ 1/2) (z : Parameter) (x : Plane) : 0 < P.density z x := by
  have h := abs_le.mp (P.delta_bound z x)
  unfold density
  nlinarith [positive_baseline k x]

lemma delta_integrable (z : Parameter) : Integrable (P.delta z) := by
  refine Integrable.mono' ((baseline_integrable k).const_mul e)
    (P.smooth z).continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact P.delta_bound z x

lemma density_integrable (z : Parameter) : Integrable (P.density z) :=
  (baseline_integrable k).add (P.delta_integrable z)

end Profiles
end FiniteMomentLaw
