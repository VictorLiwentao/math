module
public import SolvedProblems.RieszAnnulusPressure
public import SolvedProblems.RieszAnnulusLogKernel
public import SolvedProblems.RieszAnnulusIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Set Filter Real MeasureTheory Topology
variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T]

/-- The Euler potential of a radial logarithmic interaction in dimension three with
external field γr^α. z gives the positive source-shell radii. -/
def logField (μ : Measure T) (z : T→ℝ) (α γ r : ℝ) :=
  γ*r^α + ∫ t,logKernel r (z t) ∂μ

def logFlux (μ : Measure T) (z : T→ℝ) (α γ r : ℝ) :=
  γ*α*r^(α+1) + ∫ t,shellFlux (z t) r ∂μ

@[fun_prop] theorem logPrimitive_continuous : Continuous logPrimitive :=
  continuous_iff_continuousAt.mpr (fun x=>(logPrimitive_deriv x).continuousAt)

theorem numerator_joint {z : T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) :
    Continuous (fun p:ℝ×T=>radialNumerator (z p.2) p.1) := by
  unfold radialNumerator
  have hn : ∀ p : ℝ×T,4*z p.2≠0 := fun p=>mul_ne_zero (by norm_num) (zp _).ne'
  fun_prop (disch:=assumption)

theorem flux_joint {z : T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) :
    Continuous (fun p:ℝ×T=>shellFlux (z p.2) p.1) := by
  have n := numerator_joint zc zp
  unfold shellFlux radialNumeratorSlope
  have hn : ∀ p : ℝ×T,4*z p.2≠0 := fun p=>mul_ne_zero (by norm_num) (zp _).ne'
  fun_prop (disch:=assumption)

theorem logField_deriv (μ : Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) (α γ : ℝ) {r:ℝ} (hr:0<r) :
    HasDerivAt (logField μ z α γ) (logFlux μ z α γ r/r^2) r := by
  let K := Icc (r/2) (r+1)
  have hh (p : ℝ×T) (hp : p∈K ×ˢ univ) : p.1≠0 := by have a:=hp.1.1;linarith
  have fc : ContinuousOn (fun p:ℝ×T=>logKernel p.1 (z p.2)) (K ×ˢ univ) :=
    (numerator_joint zc zp).continuousOn.div continuous_fst.continuousOn hh
  have gc : ContinuousOn (fun p:ℝ×T=>shellFlux (z p.2) p.1/p.1^2) (K ×ˢ univ) :=
    (flux_joint zc zp).continuousOn.div ((continuous_fst.pow 2).continuousOn) (fun p hp=>pow_ne_zero 2 (hh p hp))
  have di := compact_integral_deriv μ (fun x t=>logKernel x (z t)) (fun x t=>shellFlux (z t) x/x^2)
    (K:=K) (x:=r) isCompact_Icc (Icc_mem_nhds (by linarith) (by linarith))
    fc gc (fun t x hx=>logKernel_deriv (hh (x,t) ⟨hx,mem_univ t⟩) _)
  have poweq : r^(α+1) = r^(α-1)*r^2 := by
    rw [←Real.rpow_natCast r 2,←Real.rpow_add hr];congr 1;ring
  convert ((hasDerivAt_rpow_const (x:=r) (p:=α) (Or.inl hr.ne')).const_mul γ).add di using 1
  · rfl
  · rw [integral_div,logFlux,poweq];field_simp

theorem logFlux_continuousOn (μ : Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) (α γ:ℝ) : ContinuousOn (logFlux μ z α γ) (Ioi 0) := by
  have h := compact_integral_continuous μ (fun r t=>shellFlux (z t) r) (flux_joint zc zp)
  exact ((continuousOn_const.mul (continuousOn_id.rpow_const (by intro r hr;exact Or.inl (ne_of_gt hr)))).add h.continuousOn)

theorem shellAverage_closed {r z : ℝ} (hr:0<r) (hz:0<z) (hn:r≠z) :
    shellAverage r z=(log (r+z)-log (r-z))/(2*r*z) := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [shellAverage_symm,shellAverage_log hr h,add_comm r z,show r-z=-(z-r) by ring,log_neg_eq_log]
    ring
  · exact shellAverage_log hz h

theorem pressure_joint {z : T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) {K : Set ℝ}
    (kp:∀ r∈K,0<r) (apart:∀ r∈K,∀ t,r≠z t) :
    ContinuousOn (fun p:ℝ×T=>shellAverage p.1 (z p.2)) (K ×ˢ univ) := by
  have z₂ : Continuous (fun p:ℝ×T=>z p.2) := zc.comp continuous_snd
  apply ContinuousOn.congr (f:=(fun p:ℝ×T=>(log (p.1+z p.2)-log (p.1-z p.2))/(2*p.1*z p.2)))
  · apply ContinuousOn.div
    · exact ((continuous_fst.add z₂).continuousOn.log (fun p hp=>(add_pos (kp _ hp.1) (zp _)).ne')).sub
        ((continuous_fst.sub z₂).continuousOn.log (fun p hp=>sub_ne_zero.mpr (apart _ hp.1 _)))
    · fun_prop
    · intro p hp;exact mul_ne_zero (mul_ne_zero two_ne_zero (kp _ hp.1).ne') (zp _).ne'
  · intro p hp
    exact shellAverage_closed (kp _ hp.1) (zp _) (apart _ hp.1 _)

theorem shellAverage_source_continuous {z : T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t)
    {r:ℝ} (hr:0<r) (hn:∀ t,r≠z t) : Continuous (fun t=>shellAverage r (z t)) := by
  have eq : (fun t=>shellAverage r (z t))=(fun t=>(log (r+z t)-log (r-z t))/(2*r*z t)) :=
    funext (fun t=>shellAverage_closed hr (zp t) (hn t))
  rw [eq]
  exact (((continuous_const.add zc).log (fun t=>(add_pos hr (zp t)).ne')).sub
        ((continuous_const.sub zc).log (fun t=>sub_ne_zero.mpr (hn t)))).div (continuous_const.mul zc)
        (fun t=>mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') (zp t).ne')

theorem logFlux_deriv (μ : Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) {a b:ℝ} (ha:0≤a) (gap:∀ t,z t≤a ∨ b≤z t) (α γ:ℝ)
    {r:ℝ} (hr:r∈Ioo a b) :
    HasDerivAt (logFlux μ z α γ)
      (γ*α*(α+1)*r^α-r^2*(∫ t,shellAverage r (z t) ∂μ)) r := by
  let K := Icc ((a+r)/2) ((r+b)/2)
  have kl {x} (hx:x∈K) : x∈Ioo a b := by
    obtain ⟨h₁,h₂⟩:=hx
    constructor <;> linarith [hr.1,hr.2]
  have hn (x) (hx:x∈K) (t) : x≠z t := by
    rcases gap t with h|h
    · exact ((kl hx).1.trans_le' h).ne'
    · exact ((kl hx).2.trans_le h).ne
  have kc := pressure_joint zc zp (K:=K) (fun x hx=>ha.trans_lt (kl hx).1) hn
  have dc := compact_integral_deriv μ (fun x t=>shellFlux (z t) x) (fun x t=>-(x^2)*shellAverage x (z t))
    (K:=K) (x:=r) isCompact_Icc (Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2]))
    (flux_joint zc zp).continuousOn (by change ContinuousOn (fun p:ℝ×T=> -(p.1^2)*shellAverage p.1 (z p.2)) _;apply ContinuousOn.mul _ kc;fun_prop)
    (fun t x hx=>shellFlux_deriv (ha.trans_lt (kl hx).1) (zp t) (hn x hx t))
  have rp := ha.trans_lt hr.1
  convert ((hasDerivAt_rpow_const (x:=r) (p:=α+1) (Or.inl rp.ne')).const_mul (γ*α)).add dc using 1
  · rfl
  · rw [integral_const_mul,add_sub_cancel_right];ring

/-- In the three-dimensional logarithmic Riesz problem, the Euler potential of a compact
probability family of strictly positive source-shell radii cannot attain its minimum at
both endpoints of a charge-free interval. The definition of logKernel agrees with the
spherical polar integral, including when the observation and source radii coincide. -/
theorem no_log_equilibrium_gap (μ : Measure T) [IsProbabilityMeasure μ] {z:T→ℝ}
    (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) {a b:ℝ} (ha:0<a) (hab:a<b)
    (gap:∀ t,z t≤a ∨ b≤z t)
    (ma:IsMinOn (logField μ z α γ) (Ioi 0) a) (mb:IsMinOn (logField μ z α γ) (Ioi 0) b) :
    False := by
  let P := fun u=>∫ t,logShell (2-α) (log (z t)) u ∂μ
  let F := logField μ z α γ
  let q := logFlux μ z α γ
  have hb:=ha.trans hab
  have lgap (t) : log (z t)≤log a ∨ log b≤log (z t) := by
    rcases gap t with h|h
    · exact Or.inl (log_le_log (zp _) h)
    · exact Or.inr (log_le_log hb h)
  have sc (t) := strictConvexOn_logShell (a:=log a) (b:=log b) (2-α) (log (z t)) (lgap t)
  have pc : StrictConvexOn ℝ (Ioo (log a) (log b)) P := by
    refine strictConvexOn_integral μ (convex_Ioo _ _) _ ?_ (fun t=>(sc t).convexOn) ?_
    · intro u hu
      have ur : exp u∈Ioo a b := by
        exact ⟨by simpa [exp_log ha] using exp_lt_exp.mpr hu.1,by simpa [exp_log hb] using exp_lt_exp.mpr hu.2⟩
      have nn (t) : exp u≠z t := by rcases gap t with h|h;exact (h.trans_lt ur.1).ne';exact (ur.2.trans_le h).ne
      apply compact_integrable
      simp only [logShell,exp_log (zp _)]
      apply continuous_const.mul
      exact shellAverage_source_continuous zc zp (exp_pos u) nn
    · rw [show {t | StrictConvexOn ℝ (Ioo (log a) (log b)) (logShell (2-α) (log (z t)))}=univ from
            eq_univ_of_forall sc,measure_univ];exact zero_lt_one
  have der (r) (hr:0<r) := logField_deriv μ zc zp α γ hr
  have qa : q a=0 := by
    have h := (ma.isLocalMin (Ioi_mem_nhds ha)).hasDerivAt_eq_zero (der a ha)
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 ha.ne')
  have qb : q b=0 := by
    have h := (mb.isLocalMin (Ioi_mem_nhds hb)).hasDerivAt_eq_zero (der b hb)
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hb.ne')
  have Fab : F b=F a := le_antisymm (isMinOn_iff.mp mb a ha) (isMinOn_iff.mp ma b hb)
  have fd (r) (hr:0<r) : HasDerivAt (fun x=>F x-F a) (q r/r^2) r := (der r hr).sub_const _
  apply no_gap_of_convex_pressure ha hab (A:=γ*α*(α+1)) (fun r=>F r-F a) (fun r=>q r/r^2) q
    (fun r=>r^2) (fun r=>r^α) P pc
  · exact fun r hr=>(fd r (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  · exact (logFlux_continuousOn μ zc zp α γ).mono (fun r hr=>ha.trans_le hr.1)
  · exact fun r hr=>fd r (ha.trans hr.1)
  · intro r hr;field_simp [(ha.trans hr.1).ne']
  · exact fun r hr=>sq_pos_of_pos (ha.trans hr.1)
  · exact fun r hr=>rpow_pos_of_pos (ha.trans hr.1) _
  · intro r hr
    have rp := ha.trans hr.1
    have ep : exp ((2-α)*log r)=r^(2-α) := by rw [rpow_def_of_pos rp,mul_comm]
    have prod : r^α*r^(2-α)=r^2 := by rw [←rpow_add rp,add_sub_cancel];norm_num
    have hd := logFlux_deriv μ zc zp ha.le gap α γ hr
    dsimp only [P,logShell]
    simp only [exp_log rp,exp_log (zp _),integral_const_mul,ep]
    convert hd using 1 <;> linear_combination -(∫ t,shellAverage r (z t) ∂μ)*prod
  · exact fun r hr=>sub_nonneg.mpr (isMinOn_iff.mp ma r (ha.trans hr.1))
  · exact sub_self _
  · exact sub_eq_zero.mpr Fab
  · exact qa
  · exact qb
end RieszAnnulus
