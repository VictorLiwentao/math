module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.Basic

@[expose] public section
noncomputable section
namespace RadiusSections
open Set MeasureTheory Filter Topology
variable {X Y : Type*}
def vertical (K : Set (X×Y)) (x : X) := {y : Y | (x,y)∈K}

theorem vertical_compact [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {K : Set (X×Y)} (ck : IsCompact K) (x : X) : IsCompact (vertical K x) := by
  have eq : vertical K x=Prod.snd '' (K ∩ (Prod.fst ⁻¹' ({x}:Set X))) := by
    ext y;constructor
    · intro h;exact ⟨(x,y),⟨h,rfl⟩,rfl⟩
    · rintro ⟨⟨a,y⟩,⟨h,e⟩,rfl⟩
      change a=x at e;subst a;exact h
  rw [eq];exact (ck.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

theorem vertical_convex [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    {K : Set (X×Y)} (cv : Convex ℝ K) (x : X) : Convex ℝ (vertical K x) := by
  intro p hp q hq a b ha hb hab
  have h:=cv (x:=(x,p)) hp (y:=(x,q)) hq ha hb hab
  change (a • x+b • x,a • p+b • q)∈K at h
  rw [←add_smul,hab,one_smul] at h;exact h

section Measure
variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [MeasureSpace Y]
  [TopologicalSpace Y] [T2Space Y] [BorelSpace Y] [IsFiniteMeasureOnCompacts (volume : Measure Y)]

def sectionVolume (K : Set (X×Y)) (x : X) := volume.real (vertical K x)

theorem section_usc [Measure.OuterRegular (volume : Measure Y)] {K : Set (X×Y)} (ck : IsCompact K) :
    UpperSemicontinuous (sectionVolume K) := by
  intro x r hr
  have ne:=(vertical_compact ck x).measure_ne_top (μ:=volume)
  have rpos : 0<r := ENNReal.toReal_nonneg.trans_lt hr
  have small : volume (vertical K x)<ENNReal.ofReal r := (ENNReal.lt_ofReal_iff_toReal_lt ne).mpr hr
  obtain ⟨U,sub,op,mu⟩:=(vertical K x).exists_isOpen_lt_of_lt (μ:=volume) _ small
  let bad:=Prod.fst '' (K ∩ Prod.snd ⁻¹' Uᶜ)
  have closed: IsClosed bad := ((ck.inter_right (op.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have outside : x∉bad := by rintro ⟨⟨y,z⟩,⟨h,k⟩,rfl⟩;exact k (sub h)
  filter_upwards [closed.isOpen_compl.mem_nhds outside] with y hy
  have inc : vertical K y⊆U := by
    intro z hz
    by_contra h;exact hy ⟨(y,z),⟨hz,h⟩,rfl⟩
  apply (ENNReal.lt_ofReal_iff_toReal_lt (vertical_compact ck y).measure_ne_top).mp
  exact (measure_mono inc).trans_lt mu

end Measure

section Integral
variable [TopologicalSpace X] [T2Space X] [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [T2Space Y] [MeasureSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
  [IsFiniteMeasureOnCompacts (volume : Measure X)] [IsFiniteMeasureOnCompacts (volume : Measure Y)]

theorem projection_integral {K : Set (X×Y)} (ck : IsCompact K) {g : X→ℝ} (cg : Continuous g) :
    Integrable (fun x=>g x*sectionVolume K x) ∧ (∫ x,g x*sectionVolume K x)=∫ p in K,g p.1 := by
  have ms:=ck.isClosed.measurableSet
  let H:=K.indicator (fun p=>g p.1)
  have hi : Integrable H (volume.prod volume) := (integrable_indicator_iff ms).mpr ((cg.comp continuous_fst).continuousOn.integrableOn_compact ck)
  have eq (x) : (∫ y,H (x,y))=g x*sectionVolume K x := by
    have id (y) : H (x,y)=(vertical K x).indicator (fun _=>g x) y := by
      by_cases h:(x,y)∈K <;> simp [H,vertical,Set.indicator,h]
    simp_rw [id]
    rw [integral_indicator (vertical_compact ck x).isClosed.measurableSet,setIntegral_const,smul_eq_mul,mul_comm];rfl
  constructor
  · simpa only [eq] using hi.integral_prod_left
  · rw [←integral_indicator ms]
    change _=∫ p,H p ∂volume.prod volume
    rw [integral_prod H hi];simp_rw [eq]

theorem mass_projection {K : Set (X×Y)} (ck : IsCompact K) :
    Integrable (sectionVolume K) ∧ (∫ x,sectionVolume K x)=volume.real K := by
  simpa only [one_mul,setIntegral_const,smul_eq_mul,mul_one] using (projection_integral ck (g:=fun _=>(1:ℝ)) continuous_const)

end Integral
end RadiusSections
