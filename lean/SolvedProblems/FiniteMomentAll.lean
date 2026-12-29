module
public import SolvedProblems.FiniteMomentExtend

@[expose] public section
noncomputable section
namespace FiniteMomentLaw.Higher
open MeasureTheory Set Metric Filter FiniteMomentHalfspace FiniteMomentRadon
open scoped ContDiff Topology

variable {n k : ℕ} {e r : ℝ}
def inL1 (F : Parameter → X n → ℝ) (h : ∀ z, Integrable (F z)) (z : Parameter) :=
  (h z).toL1 (F z)

lemma embedding_of_dominated (F : Parameter → X n → ℝ) (h : ∀ z, Integrable (F z))
    (hs : ∀ z, Continuous (F z)) (hc : ∀ x, Continuous fun z => F z x)
    (hinj : Function.Injective F) {b : X n → ℝ} (hb : Integrable b)
    (dom : ∀ z x, ‖F z x‖ ≤ b x) : Topology.IsEmbedding (inL1 F h) := by
  have inj : Function.Injective (inL1 F h) := by
    intro z w he
    apply hinj
    exact Measure.eq_of_ae_eq ((Integrable.toL1_eq_toL1_iff _ _ (h z) (h w)).mp he) (hs z) (hs w)
  have cont : Continuous (inL1 F h) := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have eq (w) : dist (inL1 F h w) (inL1 F h z) = ∫ x, dist (F w x) (F z x) := by
      rw [L1.dist_eq_integral_dist]
      apply integral_congr_ae
      unfold inL1
      filter_upwards [(h w).coeFn_toL1, (h z).coeFn_toL1] with x hw hz
      rw [hw,hz]
    simp_rw [eq]
    have lim := tendsto_integral_filter_of_dominated_convergence (l:=𝓝 z) (μ:=volume)
      (F:=fun w x => dist (F w x) (F z x)) (f:=fun _ => (0 : ℝ)) (fun x => b x + b x)
      (Eventually.of_forall fun w => ((hs w).dist (hs z)).aestronglyMeasurable)
      (Eventually.of_forall fun w => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg dist_nonneg]
        exact (dist_le_norm_add_norm _ _).trans (add_le_add (dom w x) (dom z x)))
      (hb.add hb)
      (ae_of_all _ fun x => tendsto_iff_dist_tendsto_zero.mp (hc x).continuousAt)
    simpa using lim
  exact (cont.isClosedEmbedding inj).isEmbedding

def mono (i j : ℕ) (a : Fin n → ℕ) (x : X n) := monomial i j x.1 * ∏ l, (x.2 l)^(a l)

/-- Statement of the density properties. The n+2 coordinates are grouped into
two real coordinates and a vector indexed by Fin n. The product topology on
Parameter and the norm topology on L¹ are the respective ambient topologies. -/
structure Family (k : ℕ) (ε : ℝ) (S : Set (X n)) where
  F : Parameter → X n → ℝ
  gain : ℝ
  gain_pos : 0 < gain
  smooth : ∀ z, ContDiff ℝ ∞ (F z)
  positive : ∀ z x, 0 < F z x
  integrable : ∀ z, Integrable (F z)
  probability : ∀ z, ∫ x, F z x = 1
  depth_eq : ∀ z x, D (F z) x = D (F origin) x
  relative : ∀ z x, |F z x - F origin x| ≤ ε * F origin x
  moments : ∀ z i j (a : Fin n → ℕ), i+j+(∑ l, a l) ≤ k →
    Integrable (fun x => mono i j a x * F z x) ∧
    (∫ x, mono i j a x * F z x) = ∫ x, mono i j a x * F origin x
  readout : ∀ z, (∫ x in S, F z x) = 1/2 + gain * (z 0 : ℝ)
  affine : ∀ z w v : Parameter, ∀ r : ℝ,
    (∀ i, (v i:ℝ) = r * (z i:ℝ) + (1-r) * (w i:ℝ)) →
      ∀ x, F v x = r * F z x + (1-r) * F w x
  embedding : Topology.IsEmbedding (inL1 F integrable)

lemma lift_moments (P : Profiles k e) (B : ContDiffBump (0 : Y n)) (z : Parameter)
    (i j : ℕ) (a : Fin n → ℕ) (h : i+j+(∑ l, a l) ≤ k) :
    Integrable (fun x => mono i j a x * liftF P (B.normed volume) z x) ∧
      (∫ x, mono i j a x * liftF P (B.normed volume) z x) =
        ∫ x, mono i j a x * base k x := by
  let b := B.normed volume
  let m (y : Y n) := ∏ l, (y l)^(a l)
  have h₁ : Integrable (fun p => monomial i j p * baseline k p) :=
    baseline_moment k i j (by omega) (by omega)
  have h₂ := aux_moment k a (fun l => by
    have hh : a l ≤ ∑ q, a q := Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega)
  have h₃ : Integrable (fun y => m y * b y) := by
    have cm : Continuous m := by unfold m; fun_prop
    exact (cm.mul B.continuous_normed).integrable_of_hasCompactSupport B.hasCompactSupport_normed.mul_left
  obtain ⟨h₄,h₅⟩ := P.moments z i j (by omega)
  have hi : Integrable (fun p => monomial i j p * P.delta z p) := by
    convert h₄.sub h₁ using 1
    funext p
    simp [Profiles.density]; ring
  have hz : (∫ p, monomial i j p * P.delta z p) = 0 := by
    simp_rw [Profiles.density,mul_add] at h₅
    rw [integral_add h₁ hi] at h₅
    exact add_left_cancel (h₅.trans (add_zero _).symm)
  have hi₁ : Integrable (fun x : X n => mono i j a x * base k x) := by
    rw [Measure.volume_eq_prod]
    convert h₁.mul_prod h₂ using 1
    funext; unfold mono base; ring
  have hi₂ : Integrable (fun x => mono i j a x * joint P b z x) := by
    rw [Measure.volume_eq_prod]
    convert hi.mul_prod h₃ using 1
    funext; unfold mono joint m; ring
  have eq (x : X n) : mono i j a x * joint P b z x =
      (monomial i j x.1 * P.delta z x.1) * (m x.2 * b x.2) := by unfold mono joint m; ring
  change Integrable (fun x => mono i j a x * liftF P b z x) ∧ (∫ x, mono i j a x * liftF P b z x) = _
  simp_rw [liftF, mul_add]
  refine ⟨hi₁.add hi₂,?_⟩
  rw [integral_add hi₁ hi₂]
  suffices (∫ x, mono i j a x * joint P b z x) = 0 by rw [this,add_zero]
  simp_rw [eq]
  rw [Measure.volume_eq_prod,integral_prod_mul (fun p => monomial i j p * P.delta z p)
    (fun y => m y * b y),hz,zero_mul]

lemma lift_cut (P : Profiles k e) (B : ContDiffBump (0 : Y n)) (z : Parameter) (j : ℕ) :
    (∫ x : X n in {x | x.1 ∈ lowerCut (P.slope j,0)}, liftF P (B.normed volume) z x) =
      (densityLaw (baseline k)).real (lowerCut (P.slope j,0)) + P.gain j * (z j : ℝ) := by
  have h := lower_meas (P.slope j,0)
  unfold liftF
  rw [integral_add (base_i k).integrableOn (joint_i P B.integrable_normed z).integrableOn]
  unfold base joint
  rw [cylinder_int _ _ _ h,cylinder_int _ _ _ h,aux_one,B.integral_normed,mul_one,mul_one,
    mass_density (baseline_integrable k) (fun x => (positive_baseline k x).le) h,
    P.delta_setIntegral,tsum_eq_single j,P.cut,ite_eq_left rfl,mul_comm]
  intro i hij; rw [P.cut,ite_eq_right hij,mul_zero]

lemma bump_bound (B : ContDiffBump (0 : Y n)) (k : ℕ) :
    ∃ A > (0 : ℝ), ∀ y, |B.normed volume y| ≤ A * aux k y := by
  let f := fun y => |B.normed volume y| / aux k y
  have hc : Continuous f := B.continuous_normed.abs.div (aux_smooth k).continuous
    (fun y => (aux_pos k y).ne')
  have hs : HasCompactSupport f := by
    unfold f
    simp_rw [div_eq_mul_inv]
    exact (B.hasCompactSupport_normed.comp_left (abs_zero (α:=ℝ))).mul_right
  obtain ⟨A,hA⟩ := hc.bddAbove_range_of_hasCompactSupport hs
  refine ⟨|A|+1, by positivity, fun y => (div_le_iff₀ (aux_pos k y)).mp ?_⟩
  exact (hA (mem_range_self y)).trans (by linarith [le_abs_self A])


/-- A Hilbert cube in every dimension n+2, with a fixed diagonal readout. -/
theorem canonical (n k : ℕ) {ε : ℝ} (he : 0 < ε) :
    Nonempty (Family k ε {x : X n | x.1 ∈ lowerCut (-1,0)}) := by
  obtain ⟨r,hr,hm⟩ := uniform_margin n k
  let B : ContDiffBump (0 : Y n) := ⟨r/4,r/2,by positivity,by linarith⟩
  let b := B.normed volume
  have hb : Integrable b := B.integrable_normed
  obtain ⟨A,ha,bd⟩ := bump_bound B k
  let d := min ε (1/48)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨P,hp⟩ := profiles_controlled k (div_pos hd ha) (show 0 < r/2 by positivity)
  have hrel (z : Parameter) (x : X n) : |joint P b z x| ≤ d * base k x := by
    unfold joint base
    rw [abs_mul]
    refine (mul_le_mul (P.delta_bound z x.1) (bd x.2) (abs_nonneg _)
      (mul_nonneg (div_pos hd ha).le (positive_baseline k x.1).le)).trans_eq ?_
    field_simp
  have hs (z : Parameter) (x : X n) : |joint P b z x| ≤ 1/48 * base k x :=
    (hrel z x).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (base_pos k x).le)
  have hpos (z : Parameter) (x : X n) : 0 < liftF P b z x := by
    unfold liftF
    linarith only [base_pos k x, (abs_le.mp (hs z x)).1]
  have sm (z : Parameter) : ContDiff ℝ ∞ (liftF P b z) :=
    (((smooth_baseline k).comp contDiff_fst).mul ((aux_smooth k).comp contDiff_snd)).add
      (((P.smooth z).comp contDiff_fst).mul (B.contDiff_normed.comp contDiff_snd))
  refine ⟨⟨liftF P b, P.gain 0, P.pos 0, sm, hpos, lift_i P hb,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z
    simpa [mono,monomial,base_one] using
      (lift_moments P B z 0 0 (fun _ => 0) (by simp)).2
  · intro z x
    rw [lift_origin]
    refine lift_depth P hb hs ?_ z x
    intro w u s hu nz
    have supp (y) (hy : b y ≠ 0) : ‖y‖ ≤ r/2 := by
      have hh : y ∈ Function.support (B.normed volume) := hy
      rw [B.support_normed_eq,mem_ball,dist_zero_right] at hh
      exact hh.le
    obtain ⟨h₁,h₂⟩ := joint_control P hp hb supp w u hu s nz
    exact hm u s hu h₁ h₂
  · intro z x
    rw [lift_origin,liftF,add_sub_cancel_left]
    exact (hrel z x).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (base_pos k x).le)
  · intro z i j a h
    rw [lift_origin]
    exact lift_moments P B z i j a h
  · intro z
    simpa only [P.first,baseline_bisect] using lift_cut P B z 0
  · intro z w v t h x
    have h' := P.affine z w v t h x.1
    unfold Profiles.density at h'
    unfold liftF joint
    rw [show P.delta v x.1 = t * P.delta z x.1 + (1-t) * P.delta w x.1 by linarith only [h']]
    ring
  · have inj : Function.Injective (liftF P b) := by
      intro z w h
      funext j
      apply Subtype.ext
      have hz := lift_cut P B z j
      change liftF P (B.normed volume) z = liftF P (B.normed volume) w at h
      rw [h,lift_cut P B w] at hz
      exact mul_left_cancel₀ (P.pos j).ne' (add_left_cancel hz.symm)
    refine embedding_of_dominated _ _ (fun z => (sm z).continuous) ?_ inj
      ((base_i k).const_mul 2) ?_
    · intro x
      have ct : Continuous fun z => P.delta z x.1 := by
        simpa only [Pi.sub_def,Profiles.density,add_sub_cancel_left] using
          (P.continuous_eval x.1).sub (continuous_const (y:=baseline k x.1))
      exact continuous_const.add (ct.mul continuous_const)
    · intro z x
      rw [Real.norm_of_nonneg (hpos z x).le]
      unfold liftF
      linarith only [base_pos k x,(abs_le.mp (hs z x)).2]

end FiniteMomentLaw.Higher
