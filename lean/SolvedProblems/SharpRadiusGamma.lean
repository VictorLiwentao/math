module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Set Real MeasureTheory
abbrev positiveRay := (volume : Measure ℝ).restrict (Ioi 0)
def gammaTerm (k : ℕ) (s : ℝ) := exp (-s)*s^k
def level (d : ℕ) := √(((d:ℝ)+1)*(d+(1+1:ℝ)))

theorem gamma_integrable (k : ℕ) : Integrable (gammaTerm k) positiveRay := by
  change Integrable (fun s : ℝ=>exp (-s)*s^k) positiveRay
  simpa [positiveRay,IntegrableOn] using Real.GammaIntegral_convergent (show (0:ℝ)<(k:ℝ)+1 by positivity)

theorem gamma_eval (k : ℕ) : (∫ s,gammaTerm k s ∂positiveRay)=(k.factorial:ℝ) := by
  simpa [gammaTerm,positiveRay,Real.Gamma_nat_eq_factorial] using (Real.Gamma_eq_integral (show (0:ℝ)<(k:ℝ)+1 by positivity)).symm

theorem volumeGamma_integrable (k : ℕ) {V : ℝ→ℝ} (meas : Measurable V) {C : ℝ}
    (bounded : ∀ s, 0<s→|V s|≤C) : Integrable (fun s=>gammaTerm k s*V s) positiveRay := by
  apply (gamma_integrable k).mul_bdd meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs using bounded _ hs

/-- The crossing at the gamma moment radius bounds moments of the layer variable without a
choice of normalizing constant. -/
theorem layer_moment (d k : ℕ) {a : ℝ} (ha : 0<a)
    (exactMoment : ((d+k).factorial:ℝ)=a^k*d.factorial)
    {V : ℝ→ℝ} (meas : Measurable V) {C : ℝ} (bounded : ∀ s,0<s→|V s|≤C)
    (ratio : AntitoneOn (fun s=>V s/s^d) (Ioi 0)) :
    (∫ s,gammaTerm k s*V s ∂positiveRay) ≤ a^k*(∫ s,gammaTerm 0 s*V s ∂positiveRay) := by
  let q:=V a/a^d
  have ap : 0<a^d := pow_pos ha _
  have cmp (s:ℝ) (hs:0<s) : gammaTerm k s*V s-a^k*(gammaTerm 0 s*V s) ≤
      q*gammaTerm (d+k) s-(q*a^k)*gammaTerm d s := by
    have sp : 0<s^d := pow_pos hs _
    have id : q*gammaTerm (d+k) s-(q*a^k)*gammaTerm d s=(exp (-s)*(s^k-a^k))*(q*s^d) := by
      unfold gammaTerm;rw [pow_add];ring
    rw [id,show gammaTerm k s*V s-a^k*(gammaTerm 0 s*V s)=(exp (-s)*(s^k-a^k))*V s by simp [gammaTerm];ring]
    rcases le_total s a with h|h
    · have t : q≤V s/s^d := ratio hs ha h
      apply mul_le_mul_of_nonpos_left ((le_div_iff₀ sp).mp t)
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (pow_le_pow_left₀ hs.le h _))
    · have t : V s/s^d≤q := ratio ha hs h
      apply mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp t)
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (pow_le_pow_left₀ ha.le h _))
  have l:=volumeGamma_integrable k meas bounded
  have m:=(volumeGamma_integrable 0 meas bounded).const_mul (a^k)
  have r:=(gamma_integrable (d+k)).const_mul q
  have t:=(gamma_integrable d).const_mul (q*a^k)
  have h:=integral_mono_ae (l.sub m) (r.sub t)
    (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs using cmp _ hs)
  simp only [Pi.sub_apply] at h
  rw [integral_sub l m,integral_sub r t,integral_const_mul,integral_const_mul,integral_const_mul,
    gamma_eval,gamma_eval,exactMoment] at h
  linarith only [h]

theorem gamma_level (d : ℕ) : 0<level d ∧ (d:ℝ)+1≤level d ∧ (level d)^2=((d:ℝ)+1)*(d+2) := by
  have pos : 0<((d:ℝ)+1)*(d+2) := by positivity
  have sq:=Real.sq_sqrt pos.le
  have form : level d=√(((d:ℝ)+1)*(d+2)) := by norm_num [level]
  rw [←form] at sq
  have hp : 0<level d := form ▸ Real.sqrt_pos.mpr pos
  refine ⟨hp,?_,sq⟩
  nlinarith only [sq,show 0≤(d:ℝ) by positivity,hp,sq_nonneg ((d:ℝ)+1-level d)]

theorem layer_affine (d : ℕ) {V : ℝ→ℝ} (meas : Measurable V) {C : ℝ} (bounded : ∀ s,0<s→|V s|≤C)
    (nonneg : ∀ s,0≤V s) (ratio : AntitoneOn (fun s=>V s/s^d) (Ioi 0)) {A B : ℝ} (hA : 0≤A) (hB : 0≤B) :
    (∫ s, (A+B*s)^2*(exp (-s)*V s) ∂positiveRay)≤(A+B*level d)^2*(∫ s, exp (-s)*V s ∂positiveRay) := by
  have f1 : ((d+1).factorial:ℝ)=((d:ℝ)+1)^1*d.factorial := by simp [Nat.factorial_succ]
  have f2 : ((d+2).factorial:ℝ)=(level d)^2*d.factorial := by rw [(gamma_level d).2.2];simp [Nat.factorial_succ];ring
  have h1:=layer_moment d 1 (show 0<(d:ℝ)+1 by positivity) f1 meas bounded ratio
  have h2:=layer_moment d 2 (gamma_level d).1 f2 meas bounded ratio
  let M:=∫ s,gammaTerm 0 s*V s ∂positiveRay
  have m0 : 0≤M := by apply integral_nonneg;intro s;simp [gammaTerm,nonneg _,(exp_pos _).le,mul_nonneg]
  have repr (s:ℝ) : (A+B*s)^2*(exp (-s)*V s)=A^2*(gammaTerm 0 s*V s)+(2*A*B)*(gammaTerm 1 s*V s)+B^2*(gammaTerm 2 s*V s) := by simp [gammaTerm];ring
  simp_rw [repr]
  have i0:=(volumeGamma_integrable 0 meas bounded).const_mul (A^2)
  have i1:=(volumeGamma_integrable 1 meas bounded).const_mul (2*A*B)
  have i2:=(volumeGamma_integrable 2 meas bounded).const_mul (B^2)
  have i01 : Integrable (fun s=>A^2*(gammaTerm 0 s*V s)+(2*A*B)*(gammaTerm 1 s*V s)) positiveRay := i0.add i1
  rw [integral_add i01 i2,integral_add i0 i1,integral_const_mul,integral_const_mul,integral_const_mul]
  rw [show (∫ s,exp (-s)*V s ∂positiveRay)=M by simp [M,gammaTerm]]
  change _≤((d:ℝ)+1)^1*M at h1
  change _≤(level d)^2*M at h2
  rw [pow_one] at h1
  have h1':=h1.trans (mul_le_mul_of_nonneg_right (gamma_level d).2.1 m0)
  change A^2*M+_+_≤_
  linarith only [mul_le_mul_of_nonneg_left h1' (show 0≤2*A*B by positivity),mul_le_mul_of_nonneg_left h2 (sq_nonneg B)]

end IsotropicRadius
