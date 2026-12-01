module
public import SolvedProblems.RieszAnnulusVariations
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Real Set Filter MeasureTheory Topology
variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T]

theorem support_radius_law (μ:Measure T) [μ.IsOpenPosMeasure] {z:T→ℝ} (zc:Continuous z) :
    (μ.map z).support=range z := by
  have kc := isCompact_range zc
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed kc.isClosed
    exact (ae_map_iff zc.measurable.aemeasurable kc.isClosed.measurableSet).2
      (ae_of_all _ (fun t=>mem_range_self t))
  · rintro _ ⟨t,rfl⟩
    apply (Measure.mem_support_iff_forall _).2
    intro U hU
    obtain ⟨V,hVU,ho,htV⟩ := mem_nhds_iff.mp hU
    apply lt_of_lt_of_le _ (measure_mono hVU)
    rw [Measure.map_apply zc.measurable ho.measurableSet]
    exact (ho.preimage zc).measure_pos μ ⟨t,htV⟩

theorem radius_between (μ:Measure T) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) (mins:shellMinimal (μ.map z) α γ)
    {x y c:ℝ} (hx:x∈range z) (hy:y∈range z) (hc:c∈Icc x y) : c∈range z := by
  by_contra hc'
  have kc := isCompact_range zc
  obtain ⟨a,ha⟩ := (kc.inter_right (isClosed_Iic (a:=c))).exists_isGreatest ⟨x,hx,hc.1⟩
  obtain ⟨b,hb⟩ := (kc.inter_right (isClosed_Ici (a:=c))).exists_isLeast ⟨y,hy,hc.2⟩
  have ac : a<c := lt_of_le_of_ne ha.1.2 (fun h=>hc' (h ▸ ha.1.1))
  have cb : c<b := lt_of_le_of_ne hb.1.2 (fun h=>hc' (h ▸ hb.1.1))
  have ag (t) : z t≤a ∨ b≤z t := by
    rcases le_total (z t) c with h|h
    · exact Or.inl (ha.2 ⟨mem_range_self t,h⟩)
    · exact Or.inr (hb.2 ⟨mem_range_self t,h⟩)
  obtain ⟨i,hi⟩:=ha.1.1
  obtain ⟨j,hj⟩:=hb.1.1
  exact no_log_equilibrium_gap μ zc zp α γ (hi ▸ zp i) (ac.trans cb) ag
    (hi ▸ shell_contact μ zc zp α γ mins i) (hj ▸ shell_contact μ zc zp α γ mins j)

/-- A compact probability family of positive source radii minimizing the
three-dimensional logarithmic radial energy under shell perturbations has interval
radius support. The assumptions on the compact parameterization encode a radius
law supported away from zero. -/
theorem radius_support_interval (μ:Measure T) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [Nonempty T]
    {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) (mins:shellMinimal (μ.map z) α γ) :
    ∃ a b:ℝ, 0<a ∧ a≤b ∧ (μ.map z).support=Icc a b := by
  obtain ⟨a,ha⟩ := (isCompact_range zc).exists_isLeast (range_nonempty z)
  obtain ⟨b,hb⟩ := (isCompact_range zc).exists_isGreatest (range_nonempty z)
  obtain ⟨t,ht⟩ := ha.1
  refine ⟨a,b,ht ▸ zp t,ha.2 hb.1,?_⟩
  rw [support_radius_law μ zc]
  exact Subset.antisymm (fun x hx=>⟨ha.2 hx,hb.2 hx⟩)
    (fun x hx=>radius_between μ zc zp α γ mins ha.1 hb.1 hx)
end RieszAnnulus
