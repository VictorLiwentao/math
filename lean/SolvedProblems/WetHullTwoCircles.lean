module
public import SolvedProblems.WetShellBounds
@[expose] public section
noncomputable section
namespace WetHull.TwoCircles
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace ENNReal Topology
open Shell (Plane Sphere Ray angular half)
abbrev Portion := Set.Ioo (0:ℝ) 1
theorem numeral_two : Nat.AtLeastTwo (1+1) := inferInstance
attribute [local instance 2000] numeral_two
def outer : Ray := ⟨1,one_pos⟩
def inner : Ray := ⟨1/2,by norm_num⟩
/-- The pushforward of the normalized Euclidean surface measure on the unit
circle by scaling to radius r. -/
def circle (r : Ray) : Measure Plane := angular.map (fun v : Sphere => (r:ℝ) • (v:Plane))
theorem circle_eq (r : Ray) : circle r=Shell.polarLaw (Measure.dirac r) := by
  have h : Measurable (fun x : Sphere => (x,r)) := measurable_id.prodMk measurable_const
  rw [Shell.polarLaw,Measure.prod_dirac,Measure.map_map Shell.rayPoint_meas h]
  rfl
instance (r : Ray) : IsProbabilityMeasure (circle r) := by rw [circle_eq];infer_instance
instance (r : Ray) : NullSingletonClass (circle r) where
  measure_singleton x := by
    rw [circle,Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    apply Set.Subsingleton.measure_zero _ angular
    intro v hv w hw
    change (r:ℝ) • (v:Plane)=x at hv
    change (r:ℝ) • (w:Plane)=x at hw
    exact Subtype.ext ((smul_right_injective _ r.2.ne') (hv.trans hw.symm))
theorem support (r : Ray) : ∀ᵐ x ∂circle r,‖x‖=(r:ℝ) := by
  rw [circle,ae_map_iff (by fun_prop) (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact ae_of_all _ fun v => by simp [norm_smul,Real.norm_eq_abs,abs_of_pos r.2,Shell.unit]

def law (p : Portion) := (circle outer).withDensity (fun _ => ENNReal.ofReal (p:ℝ)) +
  (circle inner).withDensity (fun _ => ENNReal.ofReal (1-(p:ℝ)))
theorem law_weights (p : Portion) : law p=ENNReal.ofReal (p:ℝ) • circle outer + ENNReal.ofReal (1-(p:ℝ)) • circle inner := by
  rw [law,withDensity_const,withDensity_const]
theorem real_apply (p : Portion) (A : Set Plane) :
    (law p).real A=(p:ℝ)*(circle outer).real A+(1-(p:ℝ))*(circle inner).real A := by
  have fin (a : ℝ) (r : Ray) : (ENNReal.ofReal a • circle r) A≠⊤ := by
    rw [Measure.smul_apply,smul_eq_mul];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [law_weights,measureReal_add_apply (fin _ _) (fin _ _),measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal p.2.1.le,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2.le)]
instance (p : Portion) : IsProbabilityMeasure (law p) where
  measure_univ := by
    simp only [law_weights,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [←ENNReal.ofReal_add p.2.1.le (sub_nonneg.mpr p.2.2.le)];simp
theorem law_ge (p : Portion) (A : Set Plane) : (p:ℝ)*(circle outer).real A ≤ (law p).real A := by
  rw [real_apply];exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.2.2.le) measureReal_nonneg)

theorem tangent_mass (p : Portion) {x : Plane} (hx : ‖x‖=1) : (law p).real (half x x)=0 := by
  have null (r : Ray) (hr : (r:ℝ)≤1) : (circle r).real (half x x)=0 := by
    have no : ∀ᵐ z ∂circle r,z∉half x x := by
      filter_upwards [support r,(circle r).ae_ne x] with z hz ne
      intro hit
      change 0≤⟪x,z-x⟫_ℝ at hit
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hx] at hit
      have dist := norm_sub_sq_real x z
      rw [hx] at dist
      have bound : ‖z‖^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr (hz.trans_le hr)) (by linarith [norm_nonneg z] : 0≤1+‖z‖)]
      exact ne (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-z)]))).symm
    have z : (circle r) (half x x)=0 := by simpa using ae_iff.mp no
    simp [measureReal_def,z]
  rw [real_apply,null outer (by rfl),null inner (by norm_num [inner])];ring
theorem depth_zero (p : Portion) {x : Plane} (hx : ‖x‖=1) : depth (law p) x=0 := by
  apply le_antisymm
  · exact (ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => measureReal_nonneg⟩ x).trans_eq (tangent_mass p hx)
  · exact le_ciInf (fun _ => measureReal_nonneg)

theorem inner_caps : ∃ b>0,∀ x u : Plane,‖x‖≤1/2 → b≤(circle outer).real (half x u) := by
  obtain ⟨b,pos,c⟩ := Shell.inner_halfspace
  refine ⟨b,pos,fun x u hx => ?_⟩
  rw [circle_eq]
  exact c (Measure.dirac outer) (1/2) (by simp [outer]) x u hx

theorem core {b : ℝ} (cap : ∀ x u : Plane,‖x‖≤1/2 → b≤(circle outer).real (half x u))
    (p : Portion) (x : Plane) (hx : ‖x‖=1/2) : (p:ℝ)*b≤depth (law p) x := by
  apply le_ciInf
  intro u
  exact (mul_le_mul_of_nonneg_left (cap x u hx.le) p.2.1.le).trans (law_ge p _)
theorem cmp_false {μ : Measure Plane} {S : Set Plane} (h : ∀ᵐ x ∂μ,x∉S) : μ.real S=0 := by
  have eq : μ S=0 := by simpa using ae_iff.mp h
  simp [measureReal_def,eq]
theorem cmp_true {μ : Measure Plane} [IsProbabilityMeasure μ] {S : Set Plane} (h : ∀ᵐ x ∂μ,x∈S) : μ.real S=1 := by
  have eq : S=ᵐ[μ] univ := by filter_upwards [h] with x hx;exact propext ⟨fun _=>mem_univ x,fun _=>hx⟩
  exact (measureReal_congr eq).trans probReal_univ
theorem wet_exact (p : Portion) {b : ℝ} (cap : ∀ x u : Plane,‖x‖≤1/2 → b≤(circle outer).real (half x u))
    {t : ℝ} (ht : 0≤t) (small : t<(p:ℝ)*b) : wetMass (law p) t=(p:ℝ) := by
  rw [wetMass,real_apply,cmp_true,cmp_false,mul_one,mul_zero,add_zero]
  · filter_upwards [support inner] with x hx
    exact not_le_of_gt (small.trans_le (core cap p x hx))
  · filter_upwards [support outer] with x hx
    exact (depth_zero p hx).trans_le ht

/-- Every inner-circle query has positive finite-sample miss probability. The
opposite halfspace is disjoint from its outward halfspace and carries positive
outer-circle mass. -/
theorem inner_miss (p : Portion) {b : ℝ} (bp : 0<b)
    (cap : ∀ x u : Plane,‖x‖≤1/2 → b≤(circle outer).real (half x u))
    (n : ℕ) {x : Plane} (hx : ‖x‖=1/2) : ((p:ℝ)*b)^n ≤ missChance (law p) n x := by
  have sub : half (-x) (-x) ⊆ (half x x)ᶜ := by
    intro z hz h
    change 0≤⟪-x,z-(-x)⟫_ℝ at hz
    change 0≤⟪x,z-x⟫_ℝ at h
    rw [sub_neg_eq_add,inner_neg_left,inner_add_right,real_inner_self_eq_norm_sq,hx] at hz
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hx] at h;linarith
  have c := (mul_le_mul_of_nonneg_left (cap (-x) (-x) (by simpa [hx])) p.2.1.le).trans (law_ge p _)
  have bound := c.trans (measureReal_mono (μ:=law p) sub)
  rw [probReal_compl_eq_one_sub (Shell.half_meas _ _)] at bound
  exact (pow_le_pow_left₀ (mul_pos p.2.1 bp).le bound n).trans (Shell.miss_lower_half x n)
theorem outer_miss (p : Portion) (n : ℕ) {x : Plane} (hx : ‖x‖=1) : missChance (law p) n x=1 := by
  have le := Shell.miss_lower_half (μ:=law p) x n
  rw [tangent_mass p hx,sub_zero,one_pow] at le
  exact le_antisymm measureReal_le_one le

theorem missing_strict (p : Portion) (n : ℕ) : (p:ℝ)< missingMass (law p) n := by
  cases n with
  | zero =>
    have empty (P : Fin 0 → Plane) : hull P=∅ := by simp [hull]
    simpa [missingMass,missChance,empty] using p.2.2
  | succ n =>
    let m := n+1
    have : NeZero m := ⟨Nat.succ_ne_zero _⟩
    obtain ⟨b,bp,cap⟩ := inner_caps
    let g := missChance (law p) m
    have gm : Measurable g := (measurable_measure_prodMk_left (joint_missing_meas (d:=2) (n:=m)) (ν:=iid (law p) m)).ennreal_toReal
    have gi (r : Ray) : Integrable g (circle r) := Integrable.of_bound gm.aestronglyMeasurable 1
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤g x from measureReal_nonneg)];exact measureReal_le_one))
    have one : (∫ x,g x ∂circle outer)=1 := by
      rw [show (1:ℝ)=(∫ _ : Plane,(1:ℝ) ∂circle outer) by simp]
      exact integral_congr_ae ((support outer).mono fun _ h => outer_miss p m h)
    have innerBound : ((p:ℝ)*b)^m≤∫ x,g x ∂circle inner := by
      rw [show ((p:ℝ)*b)^m=(∫ _ : Plane,((p:ℝ)*b)^m ∂circle inner) by simp]
      exact integral_mono_ae (integrable_const _) (gi inner) ((support inner).mono fun _ hx => inner_miss p bp cap m hx)
    change (p:ℝ)<∫ x,g x ∂law p
    rw [law_weights,integral_add_measure ((gi outer).smul_measure ENNReal.ofReal_ne_top) ((gi inner).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal p.2.1.le,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2.le),one,smul_eq_mul,smul_eq_mul,mul_one]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr p.2.2) ((pow_pos (mul_pos p.2.1 bp) m).trans_le innerBound))

/-- For the uniform mixture on the two circles and any positive coefficient in
the wet-part argument, the literal coefficient-one inequality eventually fails. -/
theorem literal_eventually_fails (p : Portion) (c : ℝ) (hc : 0<c) :
    (∀ n : ℕ,(p:ℝ)<missingMass (law p) n) ∧
    ∀ᶠ n : ℕ in atTop,wetMass (law p) (c/n)=(p:ℝ) ∧
      wetMass (law p) (c/n)<∫ P,(law p).real (hull P)ᶜ ∂iid (law p) n := by
  obtain ⟨b,bp,cap⟩ := inner_caps
  obtain ⟨N,bound⟩ := exists_nat_gt (c/((p:ℝ)*b))
  refine ⟨missing_strict p,eventually_atTop.mpr ⟨N,fun n hn => ?_⟩⟩
  have h : c/((p:ℝ)*b)<n := bound.trans_le (by exact_mod_cast hn)
  have pb := mul_pos p.2.1 bp
  have np : (0:ℝ)<n := (div_pos hc pb).trans h
  have : NeZero n := ⟨(Nat.cast_pos.mp np).ne'⟩
  have we := wet_exact p cap (div_nonneg hc.le np.le) ((div_lt_iff₀ np).mpr (by linarith [(div_lt_iff₀ pb).mp h]))
  exact ⟨we,we.trans_lt ((missing_strict p n).trans_eq (missing_expectation (law p)))⟩
end WetHull.TwoCircles
