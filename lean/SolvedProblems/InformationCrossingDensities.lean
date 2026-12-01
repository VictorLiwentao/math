module

public import SolvedProblems.InformationQuantileCoupling
public import SolvedProblems.InformationWeakAnchors

@[expose] public section
noncomputable section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Set InformationFluctuations InformationDensityLimits

def OrderedCrossing (μ ν : Measure ℝ) :=
  ∀a b : ℝ,a≤b→cdf ν a<cdf μ a→cdf μ b<cdf ν b→False

theorem cdf_crossing {p q : ℝ→ℝ} (mp : Measurable p) (mq : Measurable q) (np : ∀x,0≤p x) (nq : ∀x,0≤q x)
    (ip : Integrable p) (iq : Integrable q) [IsProbabilityMeasure (densityMeasure p)] [IsProbabilityMeasure (densityMeasure q)]
    (cv : Convex ℝ {x | q x<p x}) : OrderedCrossing (densityMeasure p) (densityMeasure q) := by
  intro a b ab pos neg
  have P (t : ℝ) := (cdf_eq_real (densityMeasure p) t).trans (density_real_set mp np measurableSet_Iic)
  have Q (t : ℝ) := (cdf_eq_real (densityMeasure q) t).trans (density_real_set mq nq measurableSet_Iic)
  rw [P,Q] at pos neg
  have eqmass : (∫x,p x)=(∫x,q x) := by
    have m:=(density_real_set mp np MeasurableSet.univ).symm.trans (show (densityMeasure p).real univ=(densityMeasure q).real univ by simp)
    simpa using m.trans (density_real_set mq nq MeasurableSet.univ)
  have left : ∃z∈Iic a,q z<p z := by
    by_contra! no
    exact (not_lt_of_ge (setIntegral_mono_on ip.integrableOn iq.integrableOn measurableSet_Iic no)) pos
  have right : ∃z∈Ioi b,q z<p z := by
    by_contra! no
    have le:=setIntegral_mono_on ip.integrableOn iq.integrableOn measurableSet_Ioi no
    have x:=integral_add_compl (measurableSet_Iic (a:=b)) ip
    have y:=integral_add_compl (measurableSet_Iic (a:=b)) iq
    rw [compl_Iic] at x y;linarith
  obtain ⟨l,hl,L⟩:=left;obtain ⟨r,hr,R⟩:=right
  have middle:=setIntegral_mono_on iq.integrableOn ip.integrableOn (measurableSet_Ioc (a:=a) (b:=b))
    (fun z hz=>(cv.ordConnected.out L R (show z∈Icc l r from ⟨le_trans hl hz.1.le,le_trans hz.2 hr.le⟩)).le)
  have split (f : ℝ→ℝ) (h : Integrable f) : (∫z in Iic b,f z)=(∫z in Iic a,f z)+∫z in Ioc a b,f z := by
    rw [←Iic_union_Ioc_eq_Iic ab,setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc h.integrableOn h.integrableOn]
  rw [split _ ip,split _ iq] at neg;linarith

/-- Positive quantile discrepancies occur only at values of the first quantile
above all the negative discrepancies. -/
theorem separate_quantiles {μ ν : Measure ℝ} (h : OrderedCrossing μ ν) {u w : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (hp : quantile μ u<quantile ν u) (hn : quantile ν w<quantile μ w) : quantile μ w≤quantile μ u := by
  by_contra! bad
  let x:=quantile μ u
  let y:=max x (quantile ν w)
  have ylt : y<quantile μ w := max_lt bad hn
  have px : cdf ν x<u := lt_of_not_ge (fun z=>hp.not_ge ((quantile_le hu _).mpr z))
  have py : cdf μ y<w := lt_of_not_ge (fun z=>ylt.not_ge ((quantile_le hw _).mpr z))
  exact h x y (le_max_left ..) (px.trans_le ((quantile_le hu _).mp le_rfl)) (py.trans_le ((quantile_le hw _).mp (le_max_right ..)))

end InformationTransport
