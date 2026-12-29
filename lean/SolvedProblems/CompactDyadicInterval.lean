module

public import SolvedProblems.CompactDyadicWedge
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Realization of the two branches inside the ordinary real L¹ of the unit interval. -/

@[expose] public section
noncomputable section
namespace OnePointGap.Dyadic
open Real MeasureTheory Set
open scoped ENNReal NNReal Classical symmDiff

abbrev IntervalL1 := Lp ℝ 1 (volume : Measure unitInterval)

theorem embed_interval {Y : Type*} [Nonempty Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure Y) [SigmaFinite μ] :
    Nonempty (Lp ℝ 1 μ →ₗᵢ[ℝ] IntervalL1) := by
  obtain ⟨ν,hν,hμ,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  let ρ := ν + Measure.dirac (Classical.arbitrary Y)
  have hρ : ρ univ ≠ 0 := by simp [ρ]
  let σ := (ρ univ)⁻¹ • ρ
  have : IsProbabilityMeasure σ := ⟨by
    rw [show σ = _ from rfl,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hρ (measure_ne_top _ _)⟩
  have hab : ν ≪ ρ := by
    intro s hs
    rw [show ρ = _ from rfl,Measure.add_apply] at hs
    exact (add_eq_zero.mp hs).1
  have hσ : μ ≪ σ :=
    (hμ.trans hab).smul_right
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  obtain ⟨f,hf,hσf⟩ := σ.exists_measurable_map_eq
  have pres : MeasurePreserving f volume σ := ⟨hf,hσf⟩
  let w (x : Y) := (μ.rnDeriv σ x).toNNReal
  have hw : Measurable w := (μ.measurable_rnDeriv σ).ennreal_toNNReal
  have H : σ.withDensity (fun x => (w x : ℝ≥0∞)) = μ := by
    apply Eq.trans _ (Measure.withDensity_rnDeriv_eq μ σ hσ)
    apply withDensity_congr_ae
    filter_upwards [μ.rnDeriv_lt_top σ] with x hx using ENNReal.coe_toNNReal hx.ne
  have E : Nonempty (Lp ℝ 1 μ →ₗᵢ[ℝ] Lp ℝ 1 σ) := by
    rw [← H]
    exact ⟨withDensitySMulLI σ hw⟩
  exact ⟨(Lp.compMeasurePreservingₗᵢ ℝ f pres).comp E.some⟩

-- Record indicator membership only. The coding space is standard Borel.
abbrev Code := Label → Bool
local instance siteMeasurable : MeasurableSpace Sites := ⊤

def code (x : Bool) (z : Domain) : Code :=
  fun i => if z ∈ supp i.2 ∧ i.1 = x then true else false
def hit (i : Label) := {a : Code | a i = true}
theorem code_meas (x : Bool) : Measurable (code x) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite ((supp_meas i.2).inter (by by_cases h : i.1 = x <;> simp [h]; exact MeasurableSet.univ; exact MeasurableSet.empty))
    measurable_const measurable_const
theorem hit_meas (i : Label) : MeasurableSet (hit i) :=
  (measurable_pi_apply (X:=fun _ : Label => Bool) i) (measurableSet_singleton true)
theorem pre_hit (x : Bool) (i : Label) :
    code x ⁻¹' hit i = if i.1=x then supp i.2 else ∅ := by
  ext z
  by_cases h : i.1=x <;> simp [hit,code,h]

def coded (c : ℝ) := ((joint c).map (code true) + (joint c).map (code false)).restrict (⋃ i, hit i)

theorem hit_mass (c : ℝ) (i : Label) : coded c (hit i) = joint c (supp i.2) := by
  rw [coded,Measure.restrict_apply (hit_meas i),Set.inter_eq_left.mpr (subset_iUnion hit i),
    Measure.add_apply,Measure.map_apply (code_meas _) (hit_meas _),Measure.map_apply (code_meas _) (hit_meas _),
    pre_hit,pre_hit]
  cases i.1 <;> simp

theorem coded_sigma {c : ℝ} (hc : 0≤c) : SigmaFinite (coded c) := by
  apply Measure.sigmaFinite_of_countable
    ((Set.countable_range hit).insert (⋃ i, hit i)ᶜ)
  · rintro s (rfl|⟨i,rfl⟩)
    · rw [coded,Measure.restrict_apply (MeasurableSet.iUnion hit_meas).compl]
      rw [Set.compl_inter_self,measure_empty]; exact ENNReal.zero_lt_top
    · rw [hit_mass,supp_mass hc]; exact ENNReal.ofReal_lt_top
  · rw [Set.sUnion_insert,Set.sUnion_range,Set.compl_union_self]

def indicator (c : ℝ) (hc : 0≤c) (i : Label) : Lp ℝ 1 (coded c) :=
  indicatorConstLp 1 (hit_meas i) (by rw [hit_mass,supp_mass hc]; exact ENNReal.ofReal_ne_top) (1:ℝ)

theorem hit_diff (c : ℝ) (i j : Label) :
    coded c (hit i ∆ hit j) =
      if i.1=j.1 then joint c (supp i.2 ∆ supp j.2)
      else joint c (supp i.2) + joint c (supp j.2) := by
  have hm := (hit_meas i).symmDiff (hit_meas j)
  have hs : hit i ∆ hit j ⊆ ⋃ k, hit k := by
    rintro z (h|h)
    · exact mem_iUnion.mpr ⟨i,h.1⟩
    · exact mem_iUnion.mpr ⟨j,h.1⟩
  rw [coded,Measure.restrict_apply hm,Set.inter_eq_left.mpr hs,Measure.add_apply,
    Measure.map_apply (code_meas _) hm,Measure.map_apply (code_meas _) hm,
    preimage_symmDiff,preimage_symmDiff,pre_hit,pre_hit,pre_hit,pre_hit]
  cases i.1 <;> cases j.1 <;> simp [add_comm,symmDiff_def]

theorem indicator_dist {c : ℝ} (hc : 0≤c) (i j : Label) :
    dist (indicator c hc i) (indicator c hc j) = distance c i j := by
  rw [indicator,indicator,dist_indicatorConstLp_eq_norm,norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp only [norm_one,ENNReal.toReal_one,div_one,Real.rpow_one,one_mul,Measure.real,hit_diff,distance]
  split_ifs
  · rw [← site_dist hc,site,site,dist_indicatorConstLp_eq_norm,norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    simp [Measure.real]
  · have hr (k : Point) : 0≤rad c (p k) := by unfold rad; positivity [(p_bounds k).1]
    rw [supp_mass hc,supp_mass hc,← ENNReal.ofReal_add (hr _) (hr _),ENNReal.toReal_ofReal (add_nonneg (hr _) (hr _))]

theorem indicator_zero {c : ℝ} (hc : 0≤c) (x : Bool) : indicator c hc (x,none) = 0 := by
  apply norm_eq_zero.mp
  rw [indicator,norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp [Measure.real,hit_mass,supp]

theorem placement {c : ℝ} (hc : 0 ≤ c) :
    ∃ f : Label → IntervalL1, (∀ x, f (x,none) = 0) ∧
      ∀ i j, dist (f i) (f j) = distance c i j := by
  have := coded_sigma hc
  obtain ⟨E⟩ := embed_interval (coded c)
  refine ⟨fun i => E (indicator c hc i),?_,?_⟩
  · intro x; simp [indicator_zero]
  · intro i j; rw [E.isometry.dist_eq,indicator_dist hc]

end OnePointGap.Dyadic
