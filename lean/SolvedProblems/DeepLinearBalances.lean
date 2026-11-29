module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Sym.Sym2.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ClusterPt
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

section

noncomputable section
namespace BalanceDynamics
open Set Filter MeasureTheory
open scoped Topology ContDiff
abbrev I := Icc (0:ℝ) 1
abbrev Curve := C(I,ℝ)
def clip (t : ℝ) : I := projIcc 0 1 zero_le_one t

theorem cont_clip : Continuous clip := continuous_projIcc (h:=zero_le_one)
theorem clip_val (t : I) : clip t = t := projIcc_val zero_le_one t
theorem path_integrable (f : Curve) (a b : ℝ) :
    IntervalIntegrable (fun t => f (clip t)) volume a b := (f.continuous.comp cont_clip).intervalIntegrable ..

def primitive (f : Curve) : Curve :=
  ⟨fun s => ∫ t in 0..s.val,f (clip t),
    (intervalIntegral.continuous_primitive (path_integrable f) 0).comp continuous_subtype_val⟩

def primL : Curve →L[ℝ] Curve :=
  LinearMap.mkContinuous
    { toFun := primitive
      map_add' := by
        intro f g; ext t
        exact intervalIntegral.integral_add (path_integrable f _ _) (path_integrable g _ _)
      map_smul' := by
        intro a f; ext t
        exact intervalIntegral.integral_smul a _ }
    1 (by
      intro f; rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
      intro t
      apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => f.norm_coe_le_norm (clip x))).trans
      rw [sub_zero,abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg f) t.property.2)

def constL {ι : Type} [Fintype ι] : (ι→ℝ) →L[ℝ] (ι→Curve) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.const (R:=ℝ) I).comp (ContinuousLinearMap.proj i)
def evalL {ι : Type} [Fintype ι] (t : I) : (ι→Curve) →L[ℝ] (ι→ℝ) :=
  ContinuousLinearMap.pi fun i => (ContinuousMap.evalCLM ℝ (M:=ℝ) t).comp (ContinuousLinearMap.proj i)
def integralL {ι : Type} [Fintype ι] : (ι→Curve) →L[ℝ] (ι→Curve) :=
  ContinuousLinearMap.pi fun i => primL.comp (ContinuousLinearMap.proj i)

end BalanceDynamics
end

end

section

noncomputable section
namespace BalanceDynamics
open Set Filter
open scoped Topology ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

def residual (G : B→B) (x : ℝ×B) : ℝ×B := (x.1,x.2-x.1 • G x.2)
def shear (b : B) : (ℝ×B) ≃L[ℝ] (ℝ×B) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ B)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (-b))
theorem residual_at (G : B→B) (b) : residual G (0,b)=(0,b) := by simp [residual]
theorem residual_smooth {G : B→B} (hg : ContDiff ℝ ω G) : ContDiff ℝ ω (residual G) :=
  contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.smul (hg.comp contDiff_snd)))
theorem residual_deriv {G : B→B} (hg : ContDiff ℝ ω G) (b : B) :
    HasFDerivAt (residual G) (shear (G b) : (ℝ×B)→L[ℝ](ℝ×B)) (0,b) := by
  have fst := (ContinuousLinearMap.fst ℝ ℝ B).hasFDerivAt (x:=(0,b))
  have snd := (ContinuousLinearMap.snd ℝ ℝ B).hasFDerivAt (x:=(0,b))
  have dg := ((hg.differentiable (by simp)).differentiableAt (x:=b)).hasFDerivAt.comp (0,b) snd
  convert! fst.prodMk (snd.sub (fst.smul dg)) using 1 <;> ext x <;> simp [residual,shear,sub_eq_add_neg]

theorem smooth_solver {G : B→B} (hg : ContDiff ℝ ω G) (b : B) :
    ∃ R : (ℝ×B)→(ℝ×B), R (0,b)=(0,b) ∧ ContDiffAt ℝ ω R (0,b) ∧
      (∀ᶠ x in 𝓝 (0,b),residual G (R x)=x) ∧
      (∀ᶠ x in 𝓝 (0,b),R (residual G x)=x) := by
  let D := (residual_smooth hg).contDiffAt (x:=(0,b))
  let e := D.toOpenPartialHomeomorph (residual G) (residual_deriv hg b) (by simp)
  have hs : (0,b) ∈ e.source := D.mem_toOpenPartialHomeomorph_source (residual_deriv hg b) (by simp)
  have ht : (0,b) ∈ e.target := residual_at G b ▸ e.map_source hs
  refine ⟨e.symm,?_,?_,?_,?_⟩
  · simpa [e,residual_at] using e.left_inv hs
  · change ContDiffAt ℝ ω (D.localInverse (residual_deriv hg b) (by simp)) (0,b)
    have h := D.to_localInverse (residual_deriv hg b) (by simp)
    rwa [residual_at G b] at h
  · filter_upwards [e.open_target.mem_nhds ht] with x hx using e.right_inv hx
  · filter_upwards [e.open_source.mem_nhds hs] with x hx using e.left_inv hx

end BalanceDynamics
end

end

section

noncomputable section
namespace BalanceDynamics
open Set Filter MeasureTheory
open scoped Topology
def unitEnd : I := 1
def iprod (r s : I) : I :=
  ⟨r.val*s.val,mul_nonneg r.2.1 s.2.1,(mul_le_of_le_one_left s.2.1 r.2.2).trans s.2.2⟩
def compress (r : I) (u : Curve) : Curve :=
  ⟨fun s => u (iprod r s),u.continuous.comp (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)⟩

theorem compress_one (u : Curve) : compress unitEnd u=u := by
  ext s; change u (iprod unitEnd s)=u s; congr 1; ext; simp [iprod,unitEnd]
theorem compress_cont (u : Curve) : Continuous (fun r => compress r u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact u.continuous.comp (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _)

theorem integral_compress (r s : I) (f : Curve) :
    r.val * primL (compress r f) s=primL f (iprod r s) := by
  change r.val * (∫x in 0..s.val,f (iprod r (clip x))) = ∫x in 0..r.val*s.val,f (clip x)
  have e : (∫x in 0..s.val,f (iprod r (clip x))) = ∫x in 0..s.val,f (clip (r.val*x)) := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [uIcc_of_le s.2.1] at hx
    have m : x∈Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans s.2.2⟩
    have m' : r.val*x∈Icc (0:ℝ) 1 := (iprod r ⟨x,m⟩).2
    simp only [clip,projIcc_of_mem zero_le_one m,projIcc_of_mem zero_le_one m']; rfl
  rw [e]
  simpa only [mul_zero,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=s.val) (fun x => f (clip x)) r.val)

theorem primitive_deriv (f : Curve) :
    HasDerivAt (fun r : ℝ => ∫x in 0..r,f (clip x)) (f unitEnd) 1 := by
  simpa [clip,unitEnd] using intervalIntegral.integral_hasDerivAt_right
    (path_integrable f 0 1) ((f.continuous.comp cont_clip).aestronglyMeasurable.stronglyMeasurableAtFilter ..)
      ((f.continuous.comp cont_clip).continuousAt (x:=1))
end BalanceDynamics
end

end

section

noncomputable section
namespace BalanceDynamics
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι]
abbrev State (ι : Type) := ι→ℝ
abbrev Path (ι : Type) := ι→Curve
def compressed (r : I) (y : Path ι) : Path ι := fun i => compress r (y i)
def evalAt (r : I) (y : Path ι) : State ι := evalL r y
def initial (x : State ι) : Path ι := constL x
theorem compressed_one (y : Path ι) : compressed unitEnd y=y := funext fun _ => compress_one _
theorem compressed_cont (y : Path ι) : Continuous fun r => compressed r y :=
  continuous_pi fun i => compress_cont _
theorem compressed_eval (r s : I) (y : Path ι) :
    evalAt s (compressed r y)=evalAt (iprod r s) y := rfl
theorem eval_end_compressed (r : I) (y : Path ι) : evalAt unitEnd (compressed r y)=evalAt r y := by
  rw [compressed_eval]; congr 1; ext; simp [iprod,unitEnd]

def Solves (X : Path ι→Path ι) (t : ℝ) (x : State ι) (y : Path ι) :=
  y=initial x+t • integralL (X y)
theorem solves_zero {X : Path ι→Path ι} {x y} (h : Solves X 0 x y) : y=initial x := by simpa [Solves] using h

theorem solves_compress {X : Path ι→Path ι} (Xc : ∀r y,X (compressed r y)=compressed r (X y))
    {t x y} (h : Solves X t x y) (r : I) : Solves X (r.val*t) x (compressed r y) := by
  unfold Solves
  ext i s
  have e := congrArg (fun z : Path ι => z i (iprod r s)) h
  change y i (iprod r s)=x i+t*primL (X y i) (iprod r s) at e
  change y i (iprod r s)=x i+(r.val*t)*primL (X (compressed r y) i) s
  rw [e,Xc,← integral_compress]
  change _=x i+(r.val*t)*primL (compress r (X y i)) s
  ring

theorem path_vel {X : Path ι→Path ι} {t x y} (h : Solves X t x y) (i : ι) :
    HasDerivWithinAt (fun s : ℝ => y i (clip s)) (t*X y i unitEnd) (Icc 0 1) 1 := by
  have der := (primitive_deriv (X y i)).const_mul t |>.const_add (x i)
  apply der.hasDerivWithinAt.congr_of_mem _ (by simp)
  intro s hs
  have e := congrArg (fun z : Path ι => z i (clip s)) h
  change y i (clip s)=x i+t*(∫a in 0..(clip s).val, X y i (clip a)) at e
  simpa [clip,projIcc_of_mem zero_le_one hs] using e

/-- A smooth choice of time-rescaled solution paths around any initial state.
Every path sufficiently close to the base constant path is uniquely determined
by the residual equation and initial data. -/
theorem parameter_paths (X : Path ι→Path ι) (hx : ContDiff ℝ ω X) (a : State ι) :
    ∃ Y : (ℝ×State ι)→Path ι, Y (0,a)=initial a ∧ ContDiffAt ℝ ω Y (0,a) ∧
      (∀ᶠ q in 𝓝 (0,a),Solves X q.1 q.2 (Y q)) ∧
      (∀ᶠ q in 𝓝 (0,initial a),∀ z,Solves X q.1 z q.2 → Y (q.1,z)=q.2) := by
  let G : Path ι→Path ι := fun y => integralL (X y)
  have gc : ContDiff ℝ ω G := (integralL (ι:=ι)).contDiff.comp hx
  obtain ⟨R,r0,rc,right,left⟩ := smooth_solver gc (initial a)
  let input : ℝ×State ι→ℝ×Path ι := fun q => (q.1,initial q.2)
  have ic : ContDiff ℝ ω input := contDiff_fst.prodMk ((constL (ι:=ι)).contDiff.comp contDiff_snd)
  let Y := fun q => (R (input q)).2
  have recd : ContDiffAt ℝ ω R (input (0,a)) := rc
  have all := recd.comp (0,a) ic.contDiffAt
  refine ⟨Y,by change (R (0,initial a)).2=_; rw [r0],contDiffAt_snd.comp (0,a) all,?_,?_⟩
  · filter_upwards [(ic.continuous.continuousAt (x:=(0,a))).tendsto right] with q good
    have fst := congrArg Prod.fst good
    have snd := congrArg Prod.snd good
    change (R (input q)).1=q.1 at fst
    change Y q-(R (input q)).1 • G (Y q)=initial q.2 at snd
    rw [fst] at snd
    exact sub_eq_iff_eq_add.mp snd
  · filter_upwards [left] with q good
    intro z sat
    have eq : residual G q=input (q.1,z) := by
      refine Prod.ext ?_ ?_
      · rfl
      change q.2-q.1 • G q.2=initial z
      exact sub_eq_iff_eq_add.mpr sat
    rw [eq] at good; exact congrArg Prod.snd good
end BalanceDynamics
end

end

section

noncomputable section
namespace BalanceDynamics
open Set Filter
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι]

/-- Remove the temporal factor from an identity of continuous germs. This
extends the velocity formula through time zero. -/
theorem cancel_time {E F : Type} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E) (f g : ℝ×E→F)
    (cf : ∀ᶠ q in 𝓝 (0,a),ContinuousAt f q) (cg : ∀ᶠ q in 𝓝 (0,a),ContinuousAt g q)
    (agree : ∀ᶠ q in 𝓝 (0,a),q.1 • f q=q.1 • g q) :
    ∀ᶠ q in 𝓝 (0,a),f q=g q := by
  filter_upwards [cf,cg,eventually_eventually_nhds.mpr agree] with q hf hg hq
  by_cases ht : q.1=0
  · rcases q with ⟨t,z⟩; dsimp at ht; subst t
    let line (s : ℝ) := (s,z)
    have line_t : Tendsto line (𝓝[≠] 0) (𝓝 (0,z)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp line_t) (hg.tendsto.comp line_t)
    filter_upwards [line_t hq,self_mem_nhdsWithin] with s hs sn
    exact (smul_right_injective F (show s≠0 from sn)) hs
  · exact (smul_right_injective F ht) (hq.self_of_nhds)

theorem endpoint_flow (V : State ι→State ι) (X : Path ι→Path ι)
    (vc : Continuous V) (hx : ContDiff ℝ ω X)
    (evaluate : ∀y r,evalAt r (X y)=V (evalAt r y)) (a : State ι) :
    ∃ P : ℝ×State ι→State ι, ContDiffAt ℝ ω P (0,a) ∧
      (∀ᶠ z in 𝓝 a, P (0,z)=z) ∧
      (∀ᶠ q in 𝓝 (0,a),fderiv ℝ P q (1,0)=V (P q)) := by
  have compX (r : I) (y : Path ι) : X (compressed r y)=compressed r (X y) := by
    ext i s
    exact congrFun ((evaluate (compressed r y) s).trans (evaluate y (iprod r s)).symm) i
  obtain ⟨Y,y0,ys,sol,unique⟩ := parameter_paths X hx a
  let P : ℝ×State ι→State ι := fun q => evalAt unitEnd (Y q)
  have smooth : ContDiffAt ℝ ω P (0,a) := (evalL (ι:=ι) unitEnd).contDiff.contDiffAt.comp _ ys
  have z0 : ∀ᶠ z in 𝓝 a,P (0,z)=z := by
    have cv : Tendsto (fun z : State ι => ((0:ℝ),z)) (𝓝 a) (𝓝 (0,a)) := continuousAt_const.prodMk continuousAt_id
    filter_upwards [cv sol] with z hz
    change evalAt unitEnd (Y (0,z))=z; rw [solves_zero hz]; rfl
  refine ⟨P,smooth,z0,?_⟩
  have pts := smooth.eventually (by simp)
  apply cancel_time a (fun q => fderiv ℝ P q (1,0)) (fun q => V (P q))
  · filter_upwards [pts] with q h
    exact (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  · exact pts.mono fun q h => vc.continuousAt.comp h.continuousAt
  have yu : Tendsto (fun q : ℝ×State ι => (q.1,Y q)) (𝓝 (0,a)) (𝓝 (0,initial a)) := by
    simpa [y0] using (continuousAt_fst.prodMk ys.continuousAt).tendsto
  filter_upwards [pts,sol,yu (eventually_eventually_nhds.mpr unique)] with q pq sq uq
  let y := Y q
  let rescale (r : ℝ) : ℝ×State ι := (r*q.1,q.2)
  have rl : HasDerivAt rescale (q.1,0) 1 := by
    simpa [rescale] using ((hasDerivAt_id' (1:ℝ)).mul_const q.1).prodMk (hasDerivAt_const (1:ℝ) q.2)
  have qe : rescale 1=q := by simp [rescale]
  have lhs : HasDerivAt (fun r => P (rescale r)) (fderiv ℝ P q (q.1,0)) 1 := by
    have hp := (pq.differentiableAt (by simp)).hasFDerivAt
    rw [← qe] at hp
    have d := hp.comp_hasDerivAt _ rl
    rw [qe] at d
    convert! d
  have rhs : HasDerivWithinAt (fun r : ℝ => evalAt (clip r) y) (q.1 • V (P q)) (Icc 0 1) 1 := by
    change HasDerivWithinAt _ (q.1 • V (evalAt unitEnd y)) _ _
    rw [← evaluate y unitEnd]
    exact hasDerivWithinAt_pi.mpr fun i => path_vel sq i
  have c : ContinuousAt (fun r : ℝ => (r*q.1,compressed (clip r) y)) 1 :=
    ((continuous_id.mul continuous_const).prodMk ((compressed_cont y).comp cont_clip)).continuousAt
  have cv : Tendsto (fun r : ℝ => (r*q.1,compressed (clip r) y)) (𝓝[Icc 0 1] 1) (𝓝 (q.1,y)) := by
    have endc : clip 1=unitEnd := by simp [clip,unitEnd]
    simpa only [endc,compressed_one,one_mul] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Icc 0 1))
  have same : (fun r => evalAt (clip r) y) =ᶠ[𝓝[Icc 0 1] 1] (fun r => P (rescale r)) := by
    filter_upwards [cv uq,self_mem_nhdsWithin] with r hu hr
    have eql : (clip r).val=r := by simp [clip,projIcc_of_mem zero_le_one hr]
    have exists_path := solves_compress compX sq (clip r)
    rw [eql] at exists_path
    have qu := hu q.2 exists_path
    change evalAt (clip r) y=evalAt unitEnd (Y (r*q.1,q.2))
    rw [qu,eval_end_compressed]
  have der := lhs.hasDerivWithinAt.congr_of_eventuallyEq_of_mem same (by simp)
  have u := (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num)) 1 (by simp)
  have eq := (der.derivWithin u).symm.trans (rhs.derivWithin u)
  simpa only [show (q.1,0) = q.1 • ((1,0) : ℝ×State ι) by simp, map_smul] using eq

end BalanceDynamics
end

end

section

noncomputable section
namespace BalanceDynamics
open Set Filter
open scoped Topology ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def transverse (v : E) (l : E→L[ℝ]ℝ) : E→L[ℝ]E :=
  ContinuousLinearMap.id ℝ E - l.smulRight v

theorem transverse_core (v : E) (l : E→L[ℝ]ℝ) (h : l v=1) : transverse v l v=0 := by
  simp [transverse,h]

theorem timeCoordinates {v a : E} (l : E→L[ℝ]ℝ) (lv : l v=1)
    {P : ℝ×E→E} {V : E→E} (va : V a=v)
    (smooth : ContDiffAt ℝ ω P (0,a)) (initial : ∀ᶠ z in 𝓝 a,P (0,z)=z)
    (velocity : ∀ᶠ q in 𝓝 (0,a),fderiv ℝ P q (1,0)=V (P q)) :
    ∃ K : E→E,K a=a ∧ ContDiffAt ℝ ω K a ∧ fderiv ℝ K a=ContinuousLinearMap.id ℝ E ∧
      (∀ᶠ x in 𝓝 a,fderiv ℝ K x (V x)=v) := by
  let S := transverse v l
  let D := l.prod S
  let param : E→ℝ×E := fun x => (0,a)+D (x-a)
  have pa : param a=(0,a) := by simp [param]
  have pd (x : E) : HasFDerivAt param D x := by
    simpa [param] using ((D.hasFDerivAt (x:=x-a)).comp x ((hasFDerivAt_id x).sub_const a)).const_add (0,a)
  have pc : ContDiff ℝ ω param := contDiff_const.add (D.contDiff.comp (contDiff_id.sub contDiff_const))
  let T : E→E := fun x => P (param x)
  have pbase := initial.self_of_nhds
  have ta : T a=a := by simpa [T,pa] using pbase
  have ps : ContDiffAt ℝ ω P (param a) := by rwa [pa]
  have ts : ContDiffAt ℝ ω T a := ps.comp _ pc.contDiffAt
  have sec : ∀ z : E,fderiv ℝ P (0,a) (0,z)=z := by
    let J := (0 : E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E)
    have jd : HasFDerivAt (fun z : E => ((0:ℝ),z)) J a := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have e := (smooth.differentiableAt (by simp)).hasFDerivAt.comp a jd
    have d := ((ContinuousLinearMap.id ℝ E).hasFDerivAt (x:=a)).congr_of_eventuallyEq initial
    have eq := e.unique d
    intro z; exact congrArg (fun q : E→L[ℝ]E => q z) eq
  have vbase : fderiv ℝ P (0,a) (1,0)=v := by rw [velocity.self_of_nhds,pbase,va]
  have td : HasFDerivAt T (ContinuousLinearEquiv.refl ℝ E : E→L[ℝ]E) a := by
    have df : HasFDerivAt P (fderiv ℝ P (0,a)) (param a) := by rw [pa]; exact (smooth.differentiableAt (by simp)).hasFDerivAt
    have dr := df.comp a (pd a)
    have eq : (ContinuousLinearEquiv.refl ℝ E : E→L[ℝ]E)=(fderiv ℝ P (0,a)).comp D := by
      ext z
      change z=fderiv ℝ P (0,a) (l z,S z)
      rw [show (l z,S z)=(l z) • ((1,0):ℝ×E)+(0,S z) by simp,map_add,map_smul,vbase,sec]
      simp [S,transverse,sub_eq_add_neg,add_comm,add_left_comm]
    rw [eq]; exact dr
  let c := ts.toOpenPartialHomeomorph T td (by simp)
  have ca : a∈c.source := ts.mem_toOpenPartialHomeomorph_source td (by simp)
  have cb : a∈c.target := by have h : T a∈c.target := c.map_source ca; rwa [ta] at h
  let K : E→E := c.symm
  have ka : K a=a := by have h : K (T a)=a := c.left_inv ca; rwa [ta] at h
  have ks : ContDiffAt ℝ ω K a := by
    change ContDiffAt ℝ ω (ts.localInverse td (by simp)) a
    have h := ts.to_localInverse td (by simp)
    rwa [ta] at h
  have invL : ∀ᶠ x in 𝓝 a,K (T x)=x := by
    filter_upwards [c.open_source.mem_nhds ca] with x h using c.left_inv h
  have invR : ∀ᶠ x in 𝓝 a,T (K x)=x := by
    filter_upwards [c.open_target.mem_nhds cb] with x h using c.right_inv h
  have dk : fderiv ℝ K a=ContinuousLinearMap.id ℝ E := by
    have h := (ts.hasStrictFDerivAt' td (by simp)).to_localInverse
    have e := h.hasFDerivAt.fderiv
    change fderiv ℝ K (T a)=_ at e
    rwa [ta] at e
  refine ⟨K,ka,ks,dk,?_⟩
  have ctp : Tendsto param (𝓝 a) (𝓝 (0,a)) := by simpa only [pa] using (pc.continuous.continuousAt (x:=a)).tendsto
  have maps : ∀ᶠ y in 𝓝 a, fderiv ℝ T y v=V (T y) := by
    filter_upwards [ctp (smooth.eventually (by simp)),ctp velocity] with y h hv
    change ContDiffAt ℝ ω P (param y) at h
    change fderiv ℝ P (param y) (1,0)=V (P (param y)) at hv
    have der := (h.differentiableAt (by simp)).hasFDerivAt.comp y (pd y)
    change fderiv ℝ (P ∘ param) y v=_
    rw [der.fderiv]; change fderiv ℝ P (param y) (l v,S v)=_
    simpa only [lv,S,transverse_core _ _ lv] using hv
  have kc : Tendsto K (𝓝 a) (𝓝 a) := by simpa only [ka] using ks.continuousAt.tendsto
  filter_upwards [invR,kc maps,kc (eventually_eventually_nhds.mpr invL),kc (ts.eventually (by simp)),ks.eventually (by simp)] with x hr hm hl tsx ksx
  have hk : HasFDerivAt K (fderiv ℝ K x) (T (K x)) := by rw [hr]; exact (ksx.differentiableAt (by simp)).hasFDerivAt
  change ContDiffAt ℝ ω T (K x) at tsx
  change ∀ᶠ w in 𝓝 (K x), K (T w)=w at hl
  have dt := hk.comp (K x) (tsx.differentiableAt (by simp)).hasFDerivAt
  have e := dt.unique (((ContinuousLinearMap.id ℝ E).hasFDerivAt (x:=K x)).congr_of_eventuallyEq hl)
  have vdir := congrArg (fun A : E→L[ℝ]E => A v) e
  change fderiv ℝ K x (fderiv ℝ T (K x) v)=v at vdir
  rwa [hm,hr] at vdir
end BalanceDynamics
end

end

section

noncomputable section
namespace BalanceDynamics
open Finset
open scoped ContDiff
abbrev Slot (h : ℕ) := Fin h ⊕ ((Fin h×Fin h) ⊕ Fin h)
def u {h} (i : Fin h) : Slot h := Sum.inl i
def A {h} (i j : Fin h) : Slot h := Sum.inr (Sum.inl (i,j))
def v {h} (i : Fin h) : Slot h := Sum.inr (Sum.inr i)
def coefficient {R : Type} [CommSemiring R] {h} (x : Slot h→R) : R :=
  ∑ i,∑ j,x (v i)*x (A i j)*x (u j)

def field {R : Type} [CommSemiring R] {h} (x : Slot h→R) : Slot h→R
  | .inl j => ∑i,x (A i j)*x (v i)
  | .inr (.inl (i,j)) => x (v i)*x (u j)
  | .inr (.inr i) => ∑j,x (A i j)*x (u j)

theorem field_smooth {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] {h} :
    ContDiff ℝ ω (field (R:=R) (h:=h)) := by
  apply contDiff_pi.mpr
  rintro (j|⟨i,j⟩|i) <;> dsimp [field] <;> fun_prop

theorem field_evaluates {h} (y : Slot h→Curve) (r : I) :
    evalL r (field y)=field (evalL r y) := by
  funext z
  rcases z with j|⟨i,j⟩|i
  · change (∑i,y (A i j)*y (v i)) r=∑i,y (A i j) r*y (v i) r; simp
  · rfl
  · change (∑j,y (A i j)*y (u j)) r=∑j,y (A i j) r*y (u j) r; simp

/-- The directional derivative of the scalar network coefficient is the
Euclidean pairing with its explicit array of partial derivatives. -/
theorem directional_gradient {h} (x z : Slot h→ℝ) :
    HasDerivAt (fun t : ℝ => coefficient (x+t • z)) (∑k,field x k*z k) 0 := by
  have lin (k : Slot h) : HasDerivAt (fun t : ℝ => x k+t*z k) (z k) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (z k)).const_add (x k)
  have d (i j : Fin h) := ((lin (v i)).mul (lin (A i j))).mul (lin (u j))
  have total := HasDerivAt.fun_sum (u:=univ) fun i _ =>
    HasDerivAt.fun_sum (u:=univ) fun j _ => d i j
  convert! total using 1 <;> try rfl
  simp only [zero_mul,add_zero,Fintype.sum_sum_type,field,Fintype.sum_prod_type,
    sum_add_distrib,add_mul,mul_sum,sum_mul]
  simp only [Pi.mul_apply,zero_mul,add_zero]
  have swap : (∑j,∑i,x (A i j)*x (v i)*z (Sum.inl j))=∑i,∑j,x (A i j)*x (v i)*z (Sum.inl j) := sum_comm
  rw [swap]
  simp only [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  dsimp [u,v,A]; ring

def balanceEntry {h} (x : Slot h→ℝ) (b : Bool) (i j : Fin h) : ℝ :=
  if b then x (v i)*x (v j)-∑k,x (A i k)*x (A j k)
  else (∑k,x (A k i)*x (A k j))-x (u i)*x (u j)

theorem balance_symm {h} (x : Slot h→ℝ) (b : Bool) (i j : Fin h) :
    balanceEntry x b i j=balanceEntry x b j i := by
  cases b <;> simp [balanceEntry,mul_comm]

def balances {h} (x : Slot h→ℝ) (k : Bool×Sym2 (Fin h)) : ℝ :=
  Sym2.lift ⟨balanceEntry x k.1,balance_symm x k.1⟩ k.2

theorem balances_smooth {h} : ContDiff ℝ ω (balances (h:=h)) := by
  apply contDiff_pi.mpr
  rintro ⟨b,s⟩
  induction s using Sym2.inductionOn with
  | _ i j => cases b <;> dsimp [balances,balanceEntry] <;> fun_prop

theorem balance_dimensions (h) : Fintype.card (Bool×Sym2 (Fin h))=h*(h+1) := by
  rw [Fintype.card_prod,Fintype.card_bool]
  have eq := Sym2.two_mul_cardinalMk_sym2 (Fin h)
  simp only [Cardinal.mk_fintype,Fintype.card_fin] at eq
  exact_mod_cast eq

theorem parameter_dimensions (h) : Fintype.card (Slot h)=h^2+2*h := by simp [Slot,pow_two]; omega
end BalanceDynamics
end

end

section

noncomputable section
namespace BalanceDynamics
open Finset
open scoped ContDiff

theorem balance_derivative {h} (x z : Slot h→ℝ) (b : Bool) (i j : Fin h) :
    HasDerivAt (fun t : ℝ => balanceEntry (x+t • z) b i j)
      (if b then z (v i)*x (v j)+x (v i)*z (v j)-
        ∑k,(z (A i k)*x (A j k)+x (A i k)*z (A j k))
       else (∑k,(z (A k i)*x (A k j)+x (A k i)*z (A k j)))-
          (z (u i)*x (u j)+x (u i)*z (u j))) 0 := by
  have lin (k : Slot h) : HasDerivAt (fun t : ℝ => x k+t*z k) (z k) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (z k)).const_add (x k)
  have dm (a b : Slot h) : HasDerivAt (fun t : ℝ => (x+t • z) a*(x+t • z) b)
      (z a*x b+x a*z b) 0 := by
    convert! (lin a).mul (lin b) using 1 <;> simp [Pi.mul_def]
  cases b
  · exact (HasDerivAt.fun_sum (u:=univ) fun k _ => dm (A k i) (A k j)).sub (dm (u i) (u j))
  · exact (dm (v i) (v j)).sub (HasDerivAt.fun_sum (u:=univ) fun k _ => dm (A i k) (A j k))

theorem balance_stationary {h} (x : Slot h→ℝ) (b : Bool) (i j : Fin h) :
    HasDerivAt (fun t : ℝ => balanceEntry (x+t • field x) b i j) 0 0 := by
  convert balance_derivative x (field x) b i j using 1
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,u,A,v,field,sum_mul,mul_sum,← sum_add_distrib] <;>
    symm <;> apply sub_eq_zero.mpr <;> apply sum_congr rfl <;> intros <;> ring

/-- The two symmetric balance matrices are conserved along every generating
scalar-loss gradient, for every parameter point, including critical points. -/
theorem balances_conserved {h} (x : Slot h→ℝ) (c : ℝ) : fderiv ℝ balances x (c • field x)=0 := by
  suffices eq : fderiv ℝ balances x (field x)=0 by rw [map_smul,eq,smul_zero]
  have ray : HasDerivAt (fun t : ℝ => x+t • field x) (field x) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (field x)).const_add x
  have d := (balances_smooth.differentiable (by simp)).differentiableAt (x:=x) |>.hasFDerivAt
  have e : HasDerivAt (fun t : ℝ => balances (x+t • field x)) (fderiv ℝ balances x (field x)) 0 := by
    have d' : HasFDerivAt balances (fderiv ℝ balances x) (x+(0:ℝ) • field x) := by simpa using d
    exact d'.comp_hasDerivAt _ ray
  have z : HasDerivAt (fun t : ℝ => balances (x+t • field x)) 0 0 := by
    apply hasDerivAt_pi.mpr; rintro ⟨b,s⟩
    induction s using Sym2.inductionOn with | _ i j => exact balance_stationary x b i j
  exact e.unique z
end BalanceDynamics
end

end

section

noncomputable section
namespace BalanceDynamics
open Set Filter
open scoped Topology ContDiff

abbrev Other {ι : Type} (i : ι) := {j : ι // j≠i}
def drop {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) : (ι→ℝ)→L[ℝ](Other i→ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.val

def Law {h} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a : Slot h→ℝ) (F : (Slot h→ℝ)→Y) :=
  ∀ᶠ x in 𝓝 a,ContDiffAt ℝ ∞ F x ∧ ∀c : ℝ,fderiv ℝ F x (c • field x)=0

/-- Infinitesimal first integrals are constant along arbitrary local scalar-loss
training trajectories, even with time-varying scalar speed. -/
theorem law_on_trajectories {h} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : Slot h→ℝ} {F : (Slot h→ℝ)→Y} (hf : Law a F) :
    ∃ U ∈ 𝓝 a, ∀(curve : ℝ→Slot h→ℝ) (c : ℝ→ℝ) (s t : ℝ),s<t →
      (∀r∈Icc s t,curve r∈U) →
      (∀r∈Icc s t,HasDerivWithinAt curve (c r • field (curve r)) (Icc s t) r) →
      F (curve s)=F (curve t) := by
  let U := {x | ContDiffAt ℝ ∞ F x ∧ ∀ c : ℝ,fderiv ℝ F x (c • field x)=0}
  refine ⟨U,hf,?_⟩
  intro curve c s t st inside vel
  have zero (r : ℝ) (hr : r∈Icc s t) : HasDerivWithinAt (F ∘ curve) 0 (Icc s t) r := by
    obtain ⟨smooth,kill⟩ := inside r hr
    have g := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt r (vel r hr)
    rwa [kill] at g
  apply (convex_Icc s t).is_const_of_fderivWithin_eq_zero
    (fun r hr => (zero r hr).differentiableWithinAt) _ (left_mem_Icc.mpr st.le) (right_mem_Icc.mpr st.le)
  intro r hr
  have eq := (zero r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc st r hr)
  simpa using eq

/-- The collection of local laws has as many independent coordinates as the
parameter dimension minus one, at every regular scalar coefficient. -/
theorem independent_laws {h} (a : Slot h→ℝ) (i : Slot h) (regular : field a i ≠ 0) :
    ∃ F : (Slot h→ℝ)→(Other i→ℝ),Law a F ∧ Function.Surjective (fderiv ℝ F a) := by
  let l : (Slot h→ℝ)→L[ℝ]ℝ := (field a i)⁻¹ • ContinuousLinearMap.proj i
  have lr : l (field a)=1 := by simp [l,regular]
  let s := transverse (field a) l
  let B := (drop i).comp s
  have bv : B (field a)=0 := by change drop i (transverse (field a) l (field a))=0; rw [transverse_core _ _ lr,map_zero]
  have onto : Function.Surjective B := by
    intro z
    let y (j : Slot h) : ℝ := if n : j≠i then z ⟨j,n⟩ else 0
    have y0 : l y=0 := by simp [l,y]
    refine ⟨y,?_⟩; funext j
    change (y-l y • field a) j=z j
    rw [y0,zero_smul,sub_zero]; exact dif_pos j.2
  obtain ⟨P,ps,pz,pv⟩ := endpoint_flow (field (R:=ℝ) (h:=h)) field field_smooth.continuous field_smooth field_evaluates a
  obtain ⟨K,ka,ks,kd,kv⟩ := timeCoordinates l lr rfl ps pz pv
  refine ⟨B ∘ K,?_,?_⟩
  · filter_upwards [ks.eventually (by simp),kv] with z k v
    refine ⟨(B.contDiff.contDiffAt.comp _ k).of_le le_top,?_⟩
    have d := B.hasFDerivAt.comp z (k.differentiableAt (by simp)).hasFDerivAt
    intro c
    rw [d.fderiv,map_smul]; change c • B (fderiv ℝ K z (field z))=0
    rw [v,bv,smul_zero]
  · have d := B.hasFDerivAt.comp a (ks.differentiableAt (by simp)).hasFDerivAt
    rw [d.fderiv,kd]; exact onto

theorem num_laws {h} (i : Slot h) : Fintype.card (Other i)=h^2+2*h-1 := by
  rw [show Fintype.card (Other i)=Fintype.card (Slot h)-1 by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j : Slot h => j=i)]
  exact congrArg (·-1) (parameter_dimensions h)

/-- A regular generating field annihilated by all local laws leaves room for
at most the parameter dimension minus one independent differentials. -/
theorem maximum_independent_laws {h m} (a : Slot h→ℝ) (i : Slot h) (reg : field a i≠0)
    {F : (Slot h→ℝ)→(Fin m→ℝ)} (law : Law a F) (surj : Function.Surjective (fderiv ℝ F a)) :
    m≤h^2+2*h-1 := by
  let D := (fderiv ℝ F a).toLinearMap
  have tangent : field a ∈ D.ker := by simpa [D] using law.self_of_nhds.2 1
  have nz : (⟨field a,tangent⟩ : D.ker)≠0 := by
    intro e
    exact reg (congrArg (fun x : D.ker => x.val i) e)
  have pos : 0<Module.finrank ℝ D.ker := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,nz⟩
  have rank := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_fin,parameter_dimensions] at rank
  omega

/-- With widths (1,h,h,1), h≥2, no family of smooth functions of the two
symmetric balance matrices represents every local first integral at a regular
point. The independent law family exceeds the balance count by h−1. -/
theorem scalar_counterexample {h} (hh : 2≤h) (a : Slot h→ℝ) (i : Slot h) (reg : field a i≠0) :
    ∃ F : (Slot h→ℝ)→(Other i→ℝ), Law a F ∧ Function.Surjective (fderiv ℝ F a) ∧
      Fintype.card (Other i) = Fintype.card (Bool×Sym2 (Fin h))+(h-1) ∧
      ¬∃ Φ : ((Bool×Sym2 (Fin h))→ℝ)→(Other i→ℝ),DifferentiableAt ℝ Φ (balances a) ∧
        F =ᶠ[𝓝 a] Φ ∘ balances := by
  obtain ⟨F,law,surj⟩ := independent_laws a i reg
  have dims : Fintype.card (Other i) = Fintype.card (Bool×Sym2 (Fin h))+(h-1) := by
    rw [num_laws,balance_dimensions,pow_two,Nat.mul_add,Nat.mul_one]; omega
  refine ⟨F,law,surj,dims,?_⟩
  rintro ⟨Φ,hφ,he⟩
  have d := hφ.hasFDerivAt.comp a (balances_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have eq := (d.congr_of_eventuallyEq he).fderiv
  rw [eq] at surj
  have post : Function.Surjective (fderiv ℝ Φ (balances a)) := fun y => by
    obtain ⟨x,hx⟩ := surj y; exact ⟨fderiv ℝ balances a x,hx⟩
  have le := LinearMap.finrank_le_finrank_of_surjective (f:=(fderiv ℝ Φ (balances a)).toLinearMap) post
  simp only [Module.finrank_pi] at le
  omega

def regularPoly {h} (i : Fin h) : MvPolynomial (Slot h) ℝ :=
  MvPolynomial.X (v i)*MvPolynomial.X (u i)

theorem regular_open_dense {h} (i : Fin h) :
    IsOpen {x : Slot h→ℝ | MvPolynomial.eval x (regularPoly i) ≠ 0} ∧
    Dense {x : Slot h→ℝ | MvPolynomial.eval x (regularPoly i) ≠ 0} ∧
    ∀x : Slot h→ℝ,MvPolynomial.eval x (regularPoly i) ≠ 0 → field x (A i i)≠0 := by
  have poly (x : Slot h→ℝ) : MvPolynomial.eval x (regularPoly i)=x (v i)*x (u i) := by simp [regularPoly]
  constructor
  · simp only [poly]; exact isOpen_ne_fun (by fun_prop) continuous_const
  constructor
  · apply (dense_pi Set.univ (s:=fun _ : Slot h => ({0}ᶜ : Set ℝ)) (fun _ _ => dense_compl_singleton 0)).mono
    intro x hx; rw [Set.mem_setOf_eq,poly]; exact mul_ne_zero (hx _ (mem_univ _)) (hx _ (mem_univ _))
  · intro x; rw [poly]; exact id

/-- On an explicit principal Zariski open dense set, the scalar architecture
has h²+2h−1 independent local laws. No differentiable local postprocessing of
the two balance matrices gives this complete independent family. -/
theorem generic_scalar_counterexample {h : ℕ} (hh : 2≤h) :
    ∃ q : MvPolynomial (Slot h) ℝ,
      IsOpen {a : Slot h→ℝ | MvPolynomial.eval a q≠0} ∧
      Dense {a : Slot h→ℝ | MvPolynomial.eval a q≠0} ∧
      ∀ a : Slot h→ℝ,MvPolynomial.eval a q≠0 →
        ∃ (i : Slot h) (F : (Slot h→ℝ)→(Other i→ℝ)),
          Law a F ∧ Function.Surjective (fderiv ℝ F a) ∧
          Fintype.card (Other i)=h^2+2*h-1 ∧
          Fintype.card (Other i)=Fintype.card (Bool×Sym2 (Fin h))+(h-1) ∧
          ¬∃ Φ : ((Bool×Sym2 (Fin h))→ℝ)→(Other i→ℝ),
            DifferentiableAt ℝ Φ (balances a) ∧ F =ᶠ[𝓝 a] Φ ∘ balances := by
  let j : Fin h := ⟨0,lt_of_lt_of_le (by decide : 0<2) hh⟩
  obtain ⟨opened,dense,reg⟩ := regular_open_dense j
  refine ⟨regularPoly j,opened,dense,?_⟩
  intro a ha
  obtain ⟨F,law,surj,gap,outside⟩ := scalar_counterexample hh a (A j j) (reg a ha)
  exact ⟨A j j,F,law,surj,num_laws _,gap,outside⟩
end BalanceDynamics
end

end
