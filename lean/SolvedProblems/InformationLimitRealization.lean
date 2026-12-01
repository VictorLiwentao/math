module

public import SolvedProblems.InformationBoundedProfiles

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Set Real Filter Topology

/-- Every centered Gaussian density times a log-concave factor occurs as a weak limit
of centered information content divided by the square root of dimension. -/
theorem realize_gaussian_factor {μ : ProbabilityMeasure ℝ} {p : ℝ→ℝ} (mp : Measurable p)
    (pn : ∀z,0≤p z) (hμ : μ.toMeasure=densityMeasure p) (int : Integrable id μ.toMeasure)
    (center : (∫ z,z ∂μ.toMeasure)=0) (cv : ConcaveOn ℝ {z | 0<p z} (fun z => log (p z)+z^2/2)) :
    WeakInfoLimit μ := by
  classical
  let s := {z | 0<p z}
  let H := fun z => log (p z)+z^2/2
  let S (n : ℕ) := s∩Icc (-(n:ℝ)) n
  let V (n : ℕ) (z : ℝ) := min (H z) (n:ℝ)
  let f n := targetProfile (S n) (V n)
  have ms : MeasurableSet s := measurableSet_lt measurable_const mp
  have mS n : MeasurableSet (S n) := ms.inter measurableSet_Icc
  have mH : Measurable H := by unfold H;fun_prop
  have mV n : Measurable (V n) := mH.min measurable_const
  have mf n : Measurable (f n) := (by unfold f targetProfile;fun_prop (disch:=exact mS n))
  have nf n z : 0≤f n z := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hin z (hz : z∈s) : exp (H z-z^2/2) = p z := by simp [H,exp_log hz]
  have bf n z : f n z≤p z := by
    by_cases h : z∈S n
    · change (S n).indicator _ z ≤ _; rw [indicator_of_mem h,←hin z h.1]
      exact exp_le_exp.mpr (sub_le_sub_right (min_le_left _ _) _)
    · simpa [f,targetProfile,h] using pn z
  have tf z : Tendsto (fun n=>f n z) atTop (𝓝 (p z)) := by
    apply tendsto_const_nhds.congr'
    by_cases hz : z∈s
    · filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |z|,
        (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (H z)] with n hn hu
      have h : z∈S n := ⟨hz,abs_le.mp hn⟩
      simp only [f,targetProfile,indicator_of_mem h,V,min_eq_left hu,hin z hz]
    · have h0 : p z=0 := le_antisymm (not_lt.mp hz) (pn z)
      filter_upwards with n
      have h : z∉S n := fun h => hz h.1
      simp [f,targetProfile,h,h0]
  have mass : massOf p=1 := by
    have h := density_integral (ρ:=p) mp pn (fun _=>1)
    rw [←hμ] at h; simpa [massOf] using h.symm
  have ip : Integrable p := Integrable.of_integral_ne_zero (show massOf p≠0 by rw [mass];norm_num)
  have iz : Integrable (fun z=>p z*z) := (density_integrable mp pn id).mp (hμ ▸ int)
  have iw : Integrable (fun z=>|z| * p z) := by
    simpa only [abs_mul,abs_of_nonneg (pn _),mul_comm] using iz.abs
  have means : meanOf p=0 := by
    rw [meanOf,mass,div_one,←center,hμ,density_integral mp pn]
    apply integral_congr_ae;filter_upwards with z;ring
  have exactμ : centeredMeasure p 1 = μ.toMeasure := by
    simp only [centeredMeasure,means,sub_zero,one_mul,show normalizedDensity p=p from by funext z;simp [normalizedDensity,mass]]
    simpa using hμ.symm
  have masses : Tendsto (fun n=>massOf (f n)) atTop (𝓝 1) := by
    rw [←mass]
    exact tendsto_integral_of_dominated_convergence p (fun n=>(mf n).aestronglyMeasurable) ip
      (fun n=>ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (nf n z)] using bf n z)) (ae_of_all _ tf)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (masses.eventually_const_lt zero_lt_one)
  have positive (n : ℕ) : 0<massOf (f (n+k)) := hk _ (Nat.le_add_left ..)
  let u (n : ℕ) : ProbabilityMeasure ℝ := ⟨centeredMeasure (f (n+k)) 1,
    center_prob (mf _) (nf _) (positive n) 1⟩
  have realz (n : ℕ) : WeakInfoLimit (u n) := by
    let j := n+k
    have hj : 0<massOf (f j) := positive n
    have cS : Convex ℝ (S j) := cv.1.inter (convex_Icc _ _)
    have cc : ConcaveOn ℝ (S j) (V j) := ((cv.subset inter_subset_left cS).inf (concaveOn_const _ cS))
    obtain ⟨v,eq,ok⟩ := bounded_profile_realizable (mS j) (mV j) cc inter_subset_right (fun z _ => min_le_right _ _) hj
    have he : v=u n := Subtype.ext eq
    rwa [←he]
  apply weak_limit_diagonal (Eventually.of_forall realz)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr;intro φ
  have h:=centered_convergence mf nf bf ip iw tf mp (by rw [mass];norm_num) (a:=fun _=>1) tendsto_const_nhds φ
  rw [exactμ] at h
  exact h.comp (tendsto_add_atTop_nat k)

/-- Realization includes the degenerate law and extended-real convex potentials
with arbitrary interval domains. -/
theorem limit_target_realizable {μ : ProbabilityMeasure ℝ} (h : LimitTarget μ) : WeakInfoLimit μ := by
  obtain h | ⟨p,mp,pn,hm,hi,hz,hc⟩ := h
  · have eq : μ=(⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ) := Subtype.ext h
    exact eq ▸ zero_information_limit
  · exact realize_gaussian_factor mp pn hm hi hz hc
end InformationFluctuations
