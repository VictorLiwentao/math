module
public import SolvedProblems.RieszAnnulusInner
public import SolvedProblems.RieszLogNondegenerate
public import SolvedProblems.RieszFiniteRadialEnergy
public import SolvedProblems.RieszSuperquadraticHole
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Set Filter Real MeasureTheory Topology

theorem interval_of_positive_support (ν:Measure ℝ) [IsProbabilityMeasure ν] (kc:IsCompact ν.support)
    (pos:ν.support⊆Ioi 0) (α γ:ℝ) (m:shellMinimal ν α γ) :
    ∃ a b:ℝ,0<a ∧ a<b ∧ ν.support=Icc a b := by
  letI : CompactSpace ν.support := isCompact_iff_compactSpace.mp kc
  letI : Nonempty ν.support := (Measure.nonempty_support (μ:=ν) (by exact NeZero.ne ν)).to_subtype
  let z : ν.support→ℝ := Subtype.val
  have zp (t:ν.support) : 0<z t := pos t.property
  have min' : shellMinimal ((supportLaw ν).map z) α γ := by simpa [z,supportLaw_map] using m
  obtain ⟨a,b,ha,hab,hs⟩ := radius_support_interval (supportLaw ν) continuous_subtype_val zp α γ min'
  rw [show (supportLaw ν).map z=ν from supportLaw_map ν] at hs
  refine ⟨a,b,ha,lt_of_le_of_ne hab ?_,hs⟩
  rintro rfl
  have hz (t:ν.support) : z t=a := by
    have h : (t:ℝ)∈Icc a a := hs.subset t.property
    exact le_antisymm h.2 h.1
  let t : ν.support := ⟨a,hs.symm.subset ⟨le_rfl,le_rfl⟩⟩
  have low := shell_contact (supportLaw ν) continuous_subtype_val zp α γ min' t
  rw [show (t:ℝ)=a from rfl] at low
  exact no_single_shell (supportLaw ν) continuous_subtype_val ha hz α γ low

/-- For compact nonnegative radius laws of finite logarithmic pair energy and with no
origin atom, genuine shell-energy minimality forces the origin into the radius support
when the confinement power is at most two. For larger powers the radius support is a
nondegenerate closed interval at strictly positive distance from zero. -/
theorem logarithmic_radius_transition (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (kc:IsCompact ν.support) (pos:∀ᵐ r∂ν,0<r) {α:ℝ} (hp:0<α) (γ:ℝ)
    (pair:Integrable (fun p:ℝ×ℝ=>logKernel p.1 p.2) (ν.prod ν)) (m:shellMinimal ν α γ) :
    (α≤2→0∈ν.support) ∧ (2<α→∃ a b:ℝ,0<a ∧ a<b ∧ ν.support=Icc a b) := by
  have nn : ν.support⊆Ici (0:ℝ) := Measure.support_subset_of_isClosed isClosed_Ici (pos.mono (fun _ h=>h.le))
  constructor
  · intro ht
    by_contra hn
    letI : CompactSpace ν.support := isCompact_iff_compactSpace.mp kc
    letI : Nonempty ν.support := (Measure.nonempty_support (μ:=ν) (by exact NeZero.ne ν)).to_subtype
    have zp (t:ν.support) : 0<(t:ℝ) :=
      lt_of_le_of_ne (nn t.property) (fun e=>hn (e ▸ t.property))
    have h := no_subquadratic_annular_law (supportLaw ν) continuous_subtype_val zp hp ht γ
    exact h (by rwa [supportLaw_map])
  · intro ht
    obtain ⟨B,hB⟩ := kc.bddAbove
    let R:=max 1 B
    have hR : 0<R := zero_lt_one.trans_le (le_max_left _ _)
    have bd : ∀ᵐ r∂ν,r∈Ioc 0 R := by
      filter_upwards [pos,Measure.support_mem_ae (μ:=ν)] with r rp rs
      exact ⟨rp,(hB rs).trans (le_max_right _ _)⟩
    have H := finiteEnergy_of_compact ν kc hp γ pair
    have lower := fun (r:ℝ) (hr:0<r)=>RieszVariation.euler_lower H m (show r∈Ioi 0 from hr)
    have co := RieszVariation.euler_contact H m pos
    obtain ⟨δ,dpos,ds⟩ := superquadratic_hole_of_contacts ν γ (RieszVariation.level logKernel (fun x=>γ*x^α) ν)
      hR ht bd (fun r _=>H.integrable_section r) lower co
    exact interval_of_positive_support ν kc (fun r hr=>dpos.trans_le (ds hr)) α γ m

end RieszAnnulus
