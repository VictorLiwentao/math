module

public import SolvedProblems.SharpRadiusEndpoint
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Set MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {d : ℕ} {f : Space d→ℝ}

def coordSq (x : Space d) := ∑ i,(x i)^2
def gauss (x : Space d) := exp (-(coordSq x)/2)

theorem trace_moment (hf : IsotropicDensity d f) :
    Integrable (fun x=>coordSq x*f x) ∧ (∫ x,coordSq x*f x)=d := by
  have innerC (i : Fin d) (x : Space d) : ⟪EuclideanSpace.single i (1:ℝ),x⟫=x i := by simp [EuclideanSpace.inner_single_left]
  have integ (i : Fin d) : Integrable (fun x : Space d=>(x i)^2*f x) := by
    simpa only [innerC] using hf.integrableSecond (EuclideanSpace.single i (1:ℝ))
  have val (i : Fin d) : (∫ x : Space d,(x i)^2*f x)=1 := by
    simpa [innerC] using hf.isotropic (EuclideanSpace.single i (1:ℝ))
  simp only [coordSq,Finset.sum_mul]
  exact ⟨integrable_finsetSum _ (fun i _=>integ i),by rw [integral_finsetSum _ (fun i _=>integ i)];simp [val]⟩

theorem gaussian_volume (d : ℕ) : Integrable (gauss (d:=d)) ∧ (∫ x : Space d,gauss x)=(√(2*π))^d := by
  let g:=fun x : ℝ=>exp (-(1/2:ℝ)*x^2)
  let G:=fun x : Fin d→ℝ=>∏ i,g (x i)
  have same (x : Space d) : gauss x=G (WithLp.ofLp x) := by
    unfold gauss G g coordSq
    rw [←Real.exp_sum]
    congr 1;rw [←Finset.mul_sum];ring
  have p:=PiLp.volume_preserving_ofLp (Fin d)
  have emb:=((MeasurableEquiv.toLp 2 (Fin d→ℝ)).symm).measurableEmbedding
  have ig : Integrable G := Integrable.fintype_prod (fun _=>integrable_exp_neg_mul_sq (by norm_num : 0<(1/2:ℝ)))
  constructor
  · change Integrable (fun x : Space d=>gauss x)
    simp_rw [same]
    exact (p.integrable_comp_emb emb).mpr ig
  · simp_rw [same]
    rw [p.integral_comp emb,integral_fintype_prod_volume_eq_pow]
    rw [Fintype.card_fin]
    change (∫ x : ℝ, exp (-(1/2:ℝ)*x^2))^d=_
    rw [integral_gaussian];congr 2;ring

/-- The optimal Gaussian entropy comparison follows from the exponential tangent inequality
and the trace of the covariance matrix. -/
theorem mode_lower (hf : IsotropicDensity d f) :
    exp (-(d:ℝ)/2)≤f 0*(√(2*π))^d := by
  let c:=exp (-(d:ℝ)/2)
  have cp : 0<c := exp_pos _
  have t:=trace_moment hf
  have g:=gaussian_volume d
  have point (x : Space d) : c*((1+(d:ℝ)/2)*f x-(1/2)*(coordSq x*f x))≤f 0*gauss x := by
    have e:=mul_le_mul_of_nonneg_left (add_one_le_exp (((d:ℝ)-coordSq x)/2)) (mul_nonneg cp.le (hf.nonneg x))
    have product : c*exp (((d:ℝ)-coordSq x)/2)=gauss x := by
      dsimp only [c,gauss];rw [←exp_add];congr 1;ring
    have upper:=mul_le_mul_of_nonneg_right (hf.mode x) (show 0≤gauss x from (exp_pos _).le)
    rw [←product] at upper
    rw [←product]
    nlinarith only [e,upper]
  have i1:=hf.integrable.const_mul (1+(d:ℝ)/2)
  have i2:=t.1.const_mul (1/2)
  have innerInt : Integrable (fun x=> (1+(d:ℝ)/2)*f x-(1/2)*(coordSq x*f x)) := i1.sub i2
  have cmp:=integral_mono (innerInt.const_mul c) (g.1.const_mul (f 0)) point
  rw [integral_const_mul,integral_sub i1 i2,integral_const_mul,integral_const_mul,integral_const_mul,hf.mass,t.2,g.2] at cmp
  change c≤_
  linarith only [cmp]

theorem level_dim {d : ℕ} (hd : 1≤d) : level d≤√6*d := by
  have h : 1≤(d:ℝ) := by exact_mod_cast hd
  have sq:= (gamma_level d).2.2
  have r:=sq_sqrt (by norm_num : (0:ℝ)≤6)
  have p : (level d)^2≤(√6*(d:ℝ))^2 := by
    rw [sq,mul_pow,r];nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤5*(d:ℝ)+2 by positivity)]
  exact (sq_le_sq₀ (gamma_level d).1.le (by positivity)).mp p

theorem absolute_bound {n : ℕ} {f : Space (n+1)→ℝ} (hf : IsotropicDensity (n+1) f)
    (x : Space (n+1)) (hx : ‖x‖≤√3) :
    exp (-√6)/√(2*π*exp 1)≤(f x)^(1/((n+1:ℕ):ℝ)) := by
  let d:=n+1
  let c:=exp (-√6)/√(2*π*exp 1)
  let q:=√(2*π)
  have dpos : 0<(d:ℝ) := by dsimp [d];positivity
  have qp : 0<q := by dsimp [q];positivity
  have c0 : 0≤c := by dsimp [c];positivity
  have cs : c=exp (-(√6+1/2))/q := by
    have es : √(exp 1)=exp (1/2) := by
      rw [←Real.sqrt_sq (show 0≤exp (1/2) from (exp_pos _).le)]
      congr 1;rw [sq,←exp_add];norm_num
    dsimp [c,q];rw [Real.sqrt_mul (by positivity : 0≤2*π),es]
    rw [show -(√6+1/2)= -√6-1/2 by ring,exp_sub];ring
  have pp : c^d=exp (-(√6+1/2)*d)/q^d := by rw [cs,div_pow,mul_comm (-(√6+1/2)) (d:ℝ),Real.exp_nat_mul]
  have comp : exp (-(√6+1/2)*d)≤exp (-level d)*exp (-(d:ℝ)/2) := by
    rw [←exp_add,exp_le_exp]
    linarith only [level_dim (d:=d) (by dsimp [d];omega)]
  have center:=mode_lower hf
  change exp (-(d:ℝ)/2)≤f 0*q^d at center
  have lb:=relative_bound hf x hx
  change exp (-level d)*f 0≤f x at lb
  have power : c^d≤f x := by
    rw [pp,div_le_iff₀ (pow_pos qp _)]
    exact comp.trans ((mul_le_mul_of_nonneg_left center (exp_pos _).le).trans (by
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right lb (pow_nonneg qp.le _)))
  have le:=Real.rpow_le_rpow (pow_nonneg c0 _) power (show 0≤1/(d:ℝ) by positivity)
  rw [←Real.rpow_natCast,←Real.rpow_mul c0,mul_one_div_cancel dpos.ne',Real.rpow_one] at le
  exact le

end IsotropicRadius
