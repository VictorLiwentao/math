module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace RieszVariation
open MeasureTheory Set Filter Topology
open scoped ENNReal

def mean (K:ℝ→ℝ→ℝ) (ν:Measure ℝ) (x:ℝ) := ∫ y,K x y ∂ν

def field (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) (x:ℝ) := V x+mean K ν x

def energy (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) :=
  (∫ x, mean K ν x ∂ν) + 2*∫ x,V x ∂ν

def mix (ν:Measure ℝ) (r θ:ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-θ) • ν + ENNReal.ofReal θ • Measure.dirac r

def shellMinimal (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) (A:Set ℝ) :=
  ∀ r∈A,∀ θ∈Icc (0:ℝ) 1,energy K V ν≤energy K V (mix ν r θ)

structure FiniteEnergy (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) : Prop where
  measurable_kernel : Measurable K.uncurry
  symmetric_kernel : ∀ x y,K x y=K y x
  integrable_section : ∀ x,Integrable (K x) ν
  integrable_mean : Integrable (mean K ν) ν
  integrable_field : Integrable V ν

theorem integral_mix (ν:Measure ℝ) (r:ℝ) {θ:ℝ} (hθ:θ∈Icc 0 1) {f:ℝ→ℝ} (fi:Integrable f ν) :
    (∫ x,f x ∂mix ν r θ)=(1-θ)*(∫ x,f x ∂ν)+θ*f r := by
  rw [mix,integral_add_measure (fi.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (show ‖f r‖ₑ<∞ from enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac]
  simp [ENNReal.toReal_ofReal hθ.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2)]

theorem energy_mix {K:ℝ→ℝ→ℝ} {V:ℝ→ℝ} {ν:Measure ℝ} (H:FiniteEnergy K V ν)
    (r:ℝ) {θ:ℝ} (hθ:θ∈Icc 0 1) :
    energy K V (mix ν r θ) =
      (1-θ)^2*(∫ x,mean K ν x ∂ν)+2*θ*(1-θ)*mean K ν r+θ^2*K r r+
        2*((1-θ)*(∫ x,V x ∂ν)+θ*V r) := by
  let L := fun x=>(1-θ)*mean K ν x+θ*K r x
  have hi := (H.integrable_mean.const_mul (1-θ)).add ((H.integrable_section r).const_mul θ)
  have inner (x) : mean K (mix ν r θ) x=L x := by
    rw [mean,integral_mix ν r hθ (H.integrable_section x),H.symmetric_kernel x r]
    rfl
  have iL : (∫ x,L x ∂ν)=(1-θ)*(∫ x,mean K ν x ∂ν)+θ*mean K ν r := by
    dsimp only [L]
    rw [integral_add (H.integrable_mean.const_mul _) ((H.integrable_section r).const_mul _),
      integral_const_mul,integral_const_mul]
    rfl
  unfold energy
  simp_rw [inner]
  rw [integral_mix ν r hθ (f:=L) hi,iL,integral_mix ν r hθ H.integrable_field]
  dsimp only [L]
  ring

def level (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) :=
  (∫ x,mean K ν x ∂ν)+(∫ x,V x ∂ν)

/-- A global lower bound for the Euler potential, deduced by testing true energy
with one added point mass. -/
theorem euler_lower {K:ℝ→ℝ→ℝ} {V:ℝ→ℝ} {ν:Measure ℝ} {A:Set ℝ}
    (H:FiniteEnergy K V ν) (m:shellMinimal K V ν A) {r:ℝ} (hr:r∈A) :
    level K V ν≤field K V ν r := by
  let c:=2*(field K V ν r-level K V ν)
  let v:=(∫ x,mean K ν x ∂ν)-2*mean K ν r+K r r
  have nn : ∀ᶠ θ:ℝ in 𝓝[>] 0,0≤c+θ*v := by
    have h1 : Iio (1:ℝ)∈𝓝[>] 0 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin,h1] with θ hθ hθ'
    have hp : 0<θ := hθ
    have hh : θ∈Icc (0:ℝ) 1 := ⟨hp.le,(show θ<1 from hθ').le⟩
    have cmp := m r hr θ hh
    rw [energy_mix H r hh] at cmp
    have pol : θ*(c+θ*v)=
      ((1-θ)^2*(∫ x,mean K ν x ∂ν)+2*θ*(1-θ)*mean K ν r+θ^2*K r r+
        2*((1-θ)*(∫ x,V x ∂ν)+θ*V r))-energy K V ν := by
      dsimp only [c,v,field,level,energy];ring
    apply nonneg_of_mul_nonneg_right (a:=θ) _ hp
    rw [pol];exact sub_nonneg.mpr cmp
  have hc : Continuous (fun θ:ℝ=>c+θ*v) := by fun_prop
  have lim : Tendsto (fun θ:ℝ=>c+θ*v) (𝓝[>] 0) (𝓝 c) := by
    simpa using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have pos := ge_of_tendsto lim nn
  dsimp only [c] at pos
  linarith

/-- The Euler potential of a probability law equals the same level almost everywhere. -/
theorem euler_contact {K:ℝ→ℝ→ℝ} {V:ℝ→ℝ} {ν:Measure ℝ} [IsProbabilityMeasure ν] {A:Set ℝ}
    (H:FiniteEnergy K V ν) (m:shellMinimal K V ν A) (supp:∀ᵐ r∂ν,r∈A) :
    ∀ᵐ r∂ν,field K V ν r=level K V ν := by
  let f:=fun r=>field K V ν r-level K V ν
  have fi : Integrable f ν := (H.integrable_field.add H.integrable_mean).sub (integrable_const _)
  have nn : 0≤ᵐ[ν] f := supp.mono (fun r hr=>sub_nonneg.mpr (euler_lower H m hr))
  have eq : (∫ r,f r ∂ν)=0 := by
    dsimp only [f,field]
    rw [integral_sub (f:=fun r=>V r+mean K ν r) (H.integrable_field.add H.integrable_mean) (integrable_const _),
      integral_add H.integrable_field H.integrable_mean]
    simp [level,add_comm]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nn fi).mp eq] with r hr
  exact sub_eq_zero.mp hr
end RieszVariation
