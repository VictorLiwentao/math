module
public import SolvedProblems.BallBorellMeans
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Normed.Module.Convex
@[expose] public section
noncomputable section
namespace SharpBallBody
open Set MeasureTheory Real Filter
open scoped Topology ENNReal
/-- Compact-set definition of κ-concavity for κ=−1/b. The endpoint b=0 is κ=−∞.
All three sets are compact; C may be the Minkowski combination itself. -/
def setwiseConcave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (b : ℝ) (μ : Measure E) : Prop :=
  ∀ (A D C : Set E),IsCompact A → IsCompact D → IsCompact C → 0<μ.real A → 0<μ.real D →
  ∀ u v : ℝ,0<u → 0<v → u+v=1 → (∀ x∈A,∀ y∈D,u • x+v • y∈C) →
    negativeMean b u v (μ.real A) (μ.real D)≤μ.real C

/-- The same inequality for arbitrary measurable input sets and every enclosing set. -/
def borelConcave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (b : ℝ) (μ : Measure E) : Prop :=
  ∀ (A D C : Set E),MeasurableSet A → MeasurableSet D → 0<μ.real A → 0<μ.real D →
  ∀ u v : ℝ,0<u → 0<v → u+v=1 → (∀ x∈A,∀ y∈D,u • x+v • y∈C) →
    negativeMean b u v (μ.real A) (μ.real D)≤μ.real C

theorem borel_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [Measure.InnerRegular μ] {b : ℝ} (bn : 0≤b) (hs : setwiseConcave b μ) :
    borelConcave b μ := by
  intro A D C ma md pa pd u v hu hv uv mix
  have mpos := mean_pos (b:=b) hu hv pa pd
  by_contra! bad
  let t := (1+μ.real C/negativeMean b u v (μ.real A) (μ.real D))/2
  have below : μ.real C/negativeMean b u v (μ.real A) (μ.real D)<1 := (div_lt_one mpos).mpr bad
  have tp : 0<t := by dsimp [t];positivity
  have tl : t<1 := by dsimp [t];linarith
  have close : μ.real C<t*negativeMean b u v (μ.real A) (μ.real D) := by
    apply (div_lt_iff₀ mpos).mp
    dsimp [t];linarith
  have smaller {S : Set E} (meas : MeasurableSet S) (pos : 0<μ.real S) :
      ∃ K : Set E,K⊆S ∧ IsCompact K ∧ t*μ.real S<μ.real K := by
    have ltS := mul_lt_of_lt_one_left pos tl
    have bound : ENNReal.ofReal (t*μ.real S)<μ S := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
      exact (ENNReal.ofReal_lt_ofReal_iff pos).mpr ltS
    obtain ⟨K,sub,ck,ltK⟩ := meas.exists_lt_isCompact bound
    refine ⟨K,sub,ck,?_⟩
    have r := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ K)).mpr ltK
    rw [ENNReal.toReal_ofReal (mul_pos tp pos).le] at r
    exact r
  obtain ⟨K,ks,ck,pk⟩ := smaller ma pa
  obtain ⟨L,ls,cl,pl⟩ := smaller md pd
  let join (z : E×E) := u • z.1+v • z.2
  have cj : Continuous join := (continuous_fst.const_smul u).add (continuous_snd.const_smul v)
  let M := join '' (K ×ˢ L)
  have cm : IsCompact M := (ck.prod cl).image cj
  have comp := hs K L M ck cl cm ((mul_pos tp pa).trans pk) ((mul_pos tp pd).trans pl) u v hu hv uv
    (fun x hx y hy => ⟨(x,y),⟨hx,hy⟩,rfl⟩)
  have sub : M⊆C := by
    intro z hz
    obtain ⟨y,hy,eq⟩ := hz
    rw [←eq]
    exact mix _ (ks hy.1) _ (ls hy.2)
  have est := (mean_mono bn hu hv (mul_pos tp pa) (mul_pos tp pd) pk.le pl.le).trans (comp.trans (measureReal_mono sub))
  exact close.not_ge ((mean_const_smul hu hv tp pa pd) ▸ est)
end SharpBallBody
