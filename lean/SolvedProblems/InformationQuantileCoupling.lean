module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
def uniform : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
instance : IsProbabilityMeasure uniform := ⟨by simp [uniform,Real.volume_Ioo]⟩

def quantile (μ : Measure ℝ) (u : ℝ) := if u∈Ioo (0:ℝ) 1 then sInf {x | u≤cdf μ x} else 0

theorem quantile_le {μ : Measure ℝ} {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) (x : ℝ) :
    quantile μ u≤x ↔ u≤cdf μ x := by
  have pos : 0<u:=hu.1
  have one : u<1:=hu.2
  have ne : ({a : ℝ | u≤cdf μ a} : Set ℝ).Nonempty := by
    obtain ⟨z,hz⟩:=((tendsto_cdf_atTop μ).eventually (lt_mem_nhds one)).exists
    exact ⟨z,hz.le⟩
  have bdd : BddBelow {a : ℝ | u≤cdf μ a} := by
    obtain ⟨z,hz⟩:=((tendsto_cdf_atBot μ).eventually (gt_mem_nhds pos)).exists
    exact ⟨z,fun a ha=>le_of_not_gt (fun h=>(not_lt_of_ge ha) ((monotone_cdf μ h.le).trans_lt hz))⟩
  rw [quantile,if_pos hu]
  constructor
  · intro h;by_contra! bad
    have near : ∀ᶠ y in 𝓝[>] x,cdf μ y<u := ((cdf μ).right_continuous x).mono (Ioi_subset_Ici_self) (gt_mem_nhds bad)
    have right : ∀ᶠ y in 𝓝[>] x,x<y := self_mem_nhdsWithin
    obtain ⟨y,hy,low⟩:=(right.and near).exists
    have lb : y≤sInf {a : ℝ|u≤cdf μ a} := le_csInf ne (fun z hz=>le_of_not_gt (fun l=>(not_lt_of_ge hz) ((monotone_cdf μ l.le).trans_lt low)))
    exact (not_lt_of_ge (lb.trans h)) hy
  · exact fun ok=>csInf_le bdd ok

theorem measurable_quantile (μ : Measure ℝ) : Measurable (quantile μ) := by
  apply measurable_of_Iic;intro x
  have eq : quantile μ ⁻¹' Iic x=(Ioo 0 1 ∩ Iic (cdf μ x)) ∪ (if 0≤x then (Ioo 0 1)ᶜ else ∅) := by
    ext u;by_cases h:u∈Ioo (0:ℝ) 1
    · simp [h,quantile_le h]
    · simp [quantile,h]
  rw [eq];exact (measurableSet_Ioo.inter measurableSet_Iic).union (by split <;> measurability)

theorem quantile_map (μ : Measure ℝ) [IsProbabilityMeasure μ] : uniform.map (quantile μ)=μ := by
  apply Measure.ext_of_Iic;intro x
  rw [Measure.map_apply (measurable_quantile _) measurableSet_Iic,uniform,Measure.restrict_apply ((measurable_quantile _) measurableSet_Iic),←ofReal_cdf]
  by_cases h:cdf μ x=1
  · have eq : quantile μ ⁻¹' Iic x ∩ Ioo 0 1=Ioo 0 1 := by
      ext u;constructor
      · exact fun e=>e.2
      · intro e;exact ⟨(quantile_le e x).mpr (h ▸ e.2.le),e⟩
    rw [eq,h,Real.volume_Ioo];simp
  · have lt:=lt_of_le_of_ne (cdf_le_one μ x) h
    have eq : quantile μ ⁻¹' Iic x ∩ Ioo 0 1=Ioc 0 (cdf μ x) := by
      ext u;constructor
      · rintro ⟨hu,e⟩;exact ⟨e.1,(quantile_le e x).mp hu⟩
      · rintro ⟨pos,le⟩;have e : u∈Ioo (0:ℝ) 1:=⟨pos,le.trans_lt lt⟩;exact ⟨(quantile_le e x).mpr le,e⟩
    rw [eq,Real.volume_Ioc,sub_zero]

def joint (μ ν : Measure ℝ) := uniform.map (fun u=>(quantile μ u,quantile ν u))
theorem joint_marginals (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (joint μ ν).map Prod.fst=μ ∧ (joint μ ν).map Prod.snd=ν := by
  have m:= (measurable_quantile μ).prodMk (measurable_quantile ν)
  exact ⟨(Measure.map_map measurable_fst m).trans (quantile_map μ),(Measure.map_map measurable_snd m).trans (quantile_map ν)⟩

end InformationTransport
