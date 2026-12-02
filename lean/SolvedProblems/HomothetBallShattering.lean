module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section

section
namespace HomothetVC
open Set Filter MeasureTheory Module
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Site (s : Set E) := {x : E // x≠0 ∧ DifferentiableAt ℝ (gauge s) x}

def normal (s : Set E) (x : Site s) := fderiv ℝ (gauge s) x.val

/-- Euler's identity for the Minkowski functional at a smooth point. -/
theorem euler (s : Set E) (x : Site s) : normal s x x.val=gauge s x.val := by
  have L : HasDerivAt (fun t : ℝ => t • x.val) x.val 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const x.val
  have h : HasFDerivAt (gauge s) (normal s x) ((1:ℝ) • x.val) := by
    simpa [normal] using x.property.2.hasFDerivAt
  have D := h.comp_hasDerivAt 1 L
  have lin : HasDerivAt (fun t : ℝ => t*gauge s x.val) (gauge s x.val) 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).mul_const (gauge s x.val)
  exact D.unique (lin.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact gauge_smul_of_nonneg ht.le x.val))

theorem dense_sites [FiniteDimensional ℝ E] [Nontrivial E] (s : Set E) (h : Convex ℝ s)
    (h0 : s∈𝓝 (0:E)) : Dense {x : E | x≠0 ∧ DifferentiableAt ℝ (gauge s) x} := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨K,lip⟩ := h.lipschitz_gauge h0
  have D : Dense {x : E | DifferentiableAt ℝ (gauge s) x} :=
    Measure.dense_of_ae (lip.ae_differentiableAt (μ:=(Basis.ofVectorSpace ℝ E).addHaar))
  exact (dense_compl_singleton (0:E)).inter_of_isOpen_left D isOpen_compl_singleton

theorem common_value [FiniteDimensional ℝ E] [Nontrivial E] {s : Set E} (h : Convex ℝ s)
    (h0 : s∈𝓝 (0:E)) {v : E} {b : ℝ} (H : ∀ x : Site s,normal s x v=b) : gauge s v=b := by
  obtain ⟨K,lip⟩ := h.lipschitz_gauge h0
  have bound (x : Site s) : |gauge s x.val-b| ≤ K*‖x.val-v‖ := by
    rw [←euler s x,←H x,←map_sub,←Real.norm_eq_abs]
    exact ((normal s x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitz ℝ lip) (norm_nonneg _))
  have all (z : E) : |gauge s z-b|≤K*‖z-v‖ :=
    le_on_closure (s:={x : E | x≠0 ∧ DifferentiableAt ℝ (gauge s) x})
      (fun x hx => bound ⟨x,hx⟩) ((lip.continuous.sub continuous_const).abs.continuousOn)
      (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousOn
      (dense_sites s h h0 z)
  apply sub_eq_zero.mp
  simpa using all v

/-- Allow translation and a change in radius. The augmented derivative is
the normal evaluated on the translation, plus the change in radius. -/
def augmented (s : Set E) (x : Site s) : Dual ℝ (E × ℝ) :=
  (normal s x).toLinearMap.comp (LinearMap.fst ℝ E ℝ)+LinearMap.snd ℝ E ℝ

theorem separates [FiniteDimensional ℝ E] [Nontrivial E] {s : Set E} (h : Convex ℝ s)
    (h0 : s∈𝓝 (0:E)) (compact : IsCompact s) (w : E × ℝ) (H : ∀ x,augmented s x w=0) : w=0 := by
  have C : ∀ x : Site s,normal s x w.1= -w.2 := by
    intro x
    have e : normal s x w.1+w.2=0 := H x
    linarith
  have pos (v : E) (hn : v≠0) : 0<gauge s v :=
    (gauge_pos (absorbent_nhds_zero h0) (compact.isVonNBounded ℝ)).mpr hn
  have forward := common_value h h0 C
  have reverse := common_value h h0 (v:=-w.1) (b:=w.2) (fun x => by rw [map_neg,C,neg_neg])
  have zero : w.1=0 := by
    by_contra hn
    have := pos w.1 hn
    have := pos (-w.1) (neg_ne_zero.mpr hn)
    linarith
  rw [zero,gauge_zero] at forward
  exact Prod.ext zero (by change w.2=0; linarith)

end HomothetVC
end

section
namespace HomothetVC
open Set Module Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
variable {s : Set E}

theorem independent_sites (h : Convex ℝ s) (h0 : s∈𝓝 (0:E)) (compact : IsCompact s) :
    ∃ x : Fin (finrank ℝ E+1) → Site s,
      ∀ b : Fin (finrank ℝ E+1)→ℝ, ∃ w : E×ℝ, ∀ i,augmented s (x i) w=b i := by
  let S := range (augmented s)
  have spans : Submodule.span ℝ S=⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z zn
    by_contra! H
    exact zn (separates h h0 compact z (fun i => H _ ⟨i,rfl⟩))
  have dim : finrank ℝ (Submodule.span ℝ S)=finrank ℝ E+1 := by
    rw [spans,finrank_top,Subspace.dual_finrank_eq,Module.finrank_prod,Module.finrank_self]
  have pick := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  rw [dim,spans] at pick
  obtain ⟨f,hf,top,indep⟩ := pick
  choose x hx using hf
  let basis := Basis.mk indep top.ge
  refine ⟨x,fun b => ?_⟩
  let T : Dual ℝ (Dual ℝ (E×ℝ)) := basis.constr ℝ b
  refine ⟨(evalEquiv ℝ (E×ℝ)).symm T,fun i => ?_⟩
  rw [hx i,apply_evalEquiv_symm_apply]
  simpa only [basis,T,Basis.mk_apply] using basis.constr_basis ℝ b i

def probe (s : Set E) (x : Site s) : E := (gauge s x.val)⁻¹ • x.val

theorem gauge_probe {x : Site s} (hp : 0<gauge s x.val) : gauge s (probe s x)=1 := by
  rw [probe,gauge_smul_of_nonneg (inv_nonneg.mpr hp.le),smul_eq_mul,inv_mul_cancel₀ hp.ne']

/-- Positive radial normalization preserves the derivative of a degree-one gauge. -/
theorem probe_derivative (x : Site s) (hp : 0<gauge s x.val) :
    HasFDerivAt (gauge s) (normal s x) (probe s x) := by
  let c := gauge s x.val
  have nz : c≠0 := hp.ne'
  let L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have eq : L (probe s x)=x.val := by simp [L,probe,c,smul_smul,hp.ne']
  have D : HasFDerivAt (gauge s) (normal s x) (L (probe s x)) := eq.symm ▸ x.property.2.hasFDerivAt
  have H := (D.comp (probe s x) L.hasFDerivAt).const_mul c⁻¹
  have func : (fun y => c⁻¹ * ((gauge s ∘ L) y))=gauge s := by
    funext y
    change c⁻¹*gauge s (c • y)=gauge s y
    rw [gauge_smul_of_nonneg hp.le,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have deriv : c⁻¹ • ((normal s x).comp L)=normal s x := by
    apply ContinuousLinearMap.ext
    intro y
    simp [L,map_smul,smul_eq_mul,←mul_assoc,nz]
  rwa [func,deriv] at H

end HomothetVC
end

section
namespace HomothetVC
open Filter Set Module
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive affine copies of a body are given by x ↦ c+r x. -/
def copy (s : Set E) (c : E) (r : ℝ) := (fun x => c+r • x) '' s

theorem copy_inverse (s : Set E) (c : E) {r : ℝ} (hr : 0<r) :
    copy s c r=(fun x => r⁻¹ • (x-c)) ⁻¹' s := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [add_sub_cancel_left,smul_smul,hr.ne'] using hx
  · intro h
    refine ⟨r⁻¹ • (y-c),h,?_⟩
    simp [smul_smul,hr.ne']

theorem copy_interior {s : Set E} {c x : E} {r : ℝ} (hr : 0<r)
    (h : r⁻¹ • (x-c)∈interior s) : x∈interior (copy s c r) := by
  rw [copy_inverse s c hr]
  have cv : Continuous (fun x : E => r⁻¹ • (x-c)) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  exact cv.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h)

/-- All subsets of the probe indices can be selected using homothets with
strict inclusion or exclusion and parameters arbitrarily near (base,1). -/
def StrictAt {k : ℕ} (s : Set E) (base : E) (p : Fin k → E) := ∀ A : Set (Fin k),
  ∀ U∈𝓝 (base,(1:ℝ)),∃ z : E×ℝ,z∈U ∧ 0<z.2 ∧ ∀ i,
    (i∈A → p i∈interior (copy s z.1 z.2)) ∧ (i∉A → p i∉closure (copy s z.1 z.2))

theorem strict_injective {k : ℕ} {s : Set E} {p : Fin k → E} {base : E} (h : StrictAt s base p) :
    Function.Injective p := by
  intro i j e
  by_contra ne
  obtain ⟨u,_,_,H⟩ := h {i} univ univ_mem
  have hi := interior_subset ((H i).1 rfl)
  have hj := (H j).2 (show j∉({i}:Set (Fin k)) from Ne.symm ne)
  exact hj (subset_closure (e ▸ hi))

theorem slope_sign {f : ℝ→ℝ} {D : ℝ} (h : HasDerivAt f D 0) (zero : f 0=0) :
    (D<0 → ∀ᶠ t in 𝓝[>] (0:ℝ),f t<0) ∧ (0<D → ∀ᶠ t in 𝓝[>] (0:ℝ),0<f t) := by
  have H := (hasDerivAt_iff_tendsto_slope_left_right.mp h).2
  constructor
  · intro neg
    filter_upwards [H (gt_mem_nhds neg),self_mem_nhdsWithin] with t hs ht
    change slope f 0 t<0 at hs
    simp only [slope_def_field,zero,sub_zero] at hs
    simpa using (div_lt_iff₀ ht).mp hs
  · intro pos
    filter_upwards [H (lt_mem_nhds pos),self_mem_nhdsWithin] with t hs ht
    change 0<slope f 0 t at hs
    simp only [slope_def_field,zero,sub_zero] at hs
    exact (div_pos_iff_of_pos_right ht).mp hs

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem residual_derivative {s : Set E} (x : Site s) (hp : 0<gauge s x.val) (w : E×ℝ) :
    HasDerivAt (fun t : ℝ => gauge s (probe s x-t • w.1)-(1+t*w.2)) (-(augmented s x w)) 0 := by
  have L : HasDerivAt (fun t : ℝ => probe s x-t • w.1) (-w.1) 0 := by
    simpa [Pi.sub_def] using! (hasDerivAt_const (0:ℝ) (probe s x)).sub ((hasDerivAt_id (0:ℝ)).smul_const w.1)
  have D := (probe_derivative x hp).comp_hasDerivAt_of_eq 0 L (by simp)
  have R : HasDerivAt (fun t : ℝ => 1+t*w.2) w.2 0 := by
    simpa [Pi.add_def] using! (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).mul_const w.2)
  have eq : (normal s x) (-w.1)-w.2= -(augmented s x w) := by
    change (normal s x) (-w.1)-w.2 = -((normal s x) w.1+w.2)
    rw [map_neg]; ring
  simpa only [eq,Function.comp_def,Pi.sub_def] using! D.sub R

theorem centered_shattering {s : Set E} (cv : Convex ℝ s) (h0 : s∈𝓝 (0:E)) (compact : IsCompact s) :
    ∃ p : Fin (finrank ℝ E+1) → E, StrictAt s 0 p := by
  obtain ⟨x,solve⟩ := independent_sites cv h0 compact
  let p := fun i => probe s (x i)
  have hp (i) : 0<gauge s (x i).val :=
    (gauge_pos (absorbent_nhds_zero h0) (compact.isVonNBounded ℝ)).mpr (x i).property.1
  refine ⟨p,fun A U hU => ?_⟩
  classical
  obtain ⟨w,hw⟩ := solve (fun i => if i∈A then 1 else -1)
  let f := fun (i : Fin (finrank ℝ E+1)) (t : ℝ) => gauge s (p i-t • w.1)-(1+t*w.2)
  have near (i) : ∀ᶠ t in 𝓝[>] (0:ℝ),(i∈A → f i t<0) ∧ (i∉A → 0<f i t) := by
    have D := residual_derivative (x i) (hp i) w
    have zero : f i 0=0 := by simp [f,p,gauge_probe (hp i)]
    have signs := slope_sign (f:=f i) D zero
    by_cases ha : i∈A
    · have neg : -(augmented s (x i) w)<0 := by rw [hw,if_pos ha]; norm_num
      simpa [ha] using signs.1 neg
    · have pos : 0 < -(augmented s (x i) w) := by rw [hw,if_neg ha]; norm_num
      simpa [ha] using signs.2 pos
  have cont : Continuous (fun t : ℝ => (t • w.1,1+t*w.2)) := by fun_prop
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ),(t • w.1,1+t*w.2)∈U :=
    (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by simpa using hU)
  have rpos : ∀ᶠ t in 𝓝[>] (0:ℝ),0<1+t*w.2 := by
    have C : Continuous (fun t : ℝ => 1+t*w.2) := by fun_prop
    exact (C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (lt_mem_nhds (by simp))
  obtain ⟨t,ut,rt,H⟩ := (u.and (rpos.and (Filter.eventually_all.mpr near))).exists
  refine ⟨(t • w.1,1+t*w.2),ut,rt,fun i => ?_⟩
  let r := 1+t*w.2
  have scaled : gauge s (r⁻¹ • (p i-t • w.1))=r⁻¹*gauge s (p i-t • w.1) :=
    gauge_smul_of_nonneg (inv_nonneg.mpr rt.le) _
  constructor
  · intro ha
    apply copy_interior rt
    apply (gauge_lt_one_iff_mem_interior cv h0).mp
    rw [scaled,←div_eq_inv_mul,div_lt_one rt]
    exact sub_neg.mp ((H i).1 ha)
  · intro ha
    have closed : IsClosed (copy s (t • w.1) r) :=
      (compact.image (show Continuous (fun y : E => t • w.1+r • y) by fun_prop)).isClosed
    rw [closed.closure_eq,copy_inverse _ _ rt]
    intro inside
    have le := (gauge_le_one_iff_mem_closure cv h0).mpr (subset_closure inside)
    rw [scaled,←div_eq_inv_mul,div_le_one rt] at le
    exact (sub_pos.mp ((H i).2 ha)).not_ge le

end HomothetVC
end

section
namespace HomothetVC
open Set Filter Module
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shifted (s : Set E) (z : E) := (fun u => z+u) ⁻¹' s

theorem shifted_copy (s : Set E) (z c : E) (r : ℝ) :
    copy (shifted s z) c r=copy s (c-r • z) r := by
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨z+u,hu,by dsimp only; rw [smul_add]; abel⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨u-z,?_,?_⟩
    · simpa [shifted] using hu
    · dsimp only; rw [smul_sub]; abel

theorem transport_strict {k : ℕ} {s : Set E} {z : E} {p : Fin k→E}
    (h : StrictAt (shifted s z) 0 p) : StrictAt s (-z) p := by
  intro A U hU
  let T := fun v : E×ℝ => (v.1-v.2 • z,v.2)
  have cv : Continuous T := by unfold T; fun_prop
  have e : T (0,1)=(-z,1) := by simp [T]
  have V : T ⁻¹' U∈𝓝 (0,1) := cv.continuousAt.preimage_mem_nhds (e.symm ▸ hU)
  obtain ⟨v,hv,pos,H⟩ := h A _ V
  refine ⟨T v,hv,pos,fun i => ?_⟩
  simpa only [shifted_copy,T] using H i

/-- The homothet theorem for every real finite-dimensional normed space of positive
dimension, without assuming that the original convex body is already centered. -/
theorem convex_body_shatters [FiniteDimensional ℝ E] [Nontrivial E] {s : Set E}
    (cv : Convex ℝ s) (compact : IsCompact s) (inter : (interior s).Nonempty) :
    ∃ p : Fin (finrank ℝ E+1) → E, Function.Injective p ∧ ∃ base : E,StrictAt s base p := by
  obtain ⟨z,inside⟩ := inter
  have cs : Convex ℝ (shifted s z) := cv.translate_preimage_right z
  have ks : IsCompact (shifted s z) := (Homeomorph.addLeft z).isCompact_preimage.mpr compact
  have near : shifted s z∈𝓝 (0:E) := (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
    (show s∈𝓝 (z+0) by rw [add_zero]; exact mem_interior_iff_mem_nhds.mp inside)
  obtain ⟨p,Hp⟩ := centered_shattering cs near ks
  exact ⟨p,strict_injective Hp,-z,transport_strict Hp⟩

/-- Ordinary shattering by positive homothets. -/
def Shatters {k : ℕ} (s : Set E) (p : Fin k→E) := ∀ A : Set (Fin k),∃ c : E,∃ r : ℝ,0<r ∧
  ∀ i,p i∈copy s c r ↔ i∈A

theorem strict_shatters {k : ℕ} {s : Set E} {p : Fin k→E} {b : E} (h : StrictAt s b p) :
    Shatters s p := by
  intro A
  obtain ⟨v,_,pos,H⟩ := h A univ univ_mem
  exact ⟨v.1,v.2,pos,fun i => ⟨fun hi => by
    by_contra outside
    exact (H i).2 outside (subset_closure hi),fun hi => interior_subset ((H i).1 hi)⟩⟩

abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem positive_dimension (d : ℕ) (hd : 0<d) {s : Set (Euclid d)} (cv : Convex ℝ s)
    (compact : IsCompact s) (inter : (interior s).Nonempty) :
    ∃ p : Fin (d+1)→Euclid d, Function.Injective p ∧ ∃ base,StrictAt s base p := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have dim : finrank ℝ (Euclid d)=d := finrank_euclideanSpace_fin
  have H := convex_body_shatters cv compact inter
  rw [dim] at H
  exact H

/-- In dimension zero the space itself is a compact convex body with interior.
No positive copy can omit its only point, so one probe cannot be shattered. -/
theorem dimension_zero :
    Convex ℝ (univ : Set (Euclid 0)) ∧ IsCompact (univ : Set (Euclid 0)) ∧
    (interior (univ : Set (Euclid 0))).Nonempty ∧ ∀ p : Fin 1→Euclid 0,¬Shatters univ p := by
  refine ⟨convex_univ,?_,by simp,?_⟩
  · have e : (univ : Set (Euclid 0))={0} := by ext x; simp [Subsingleton.elim x 0]
    rw [e]; exact isCompact_singleton
  · intro p shattered
    obtain ⟨c,r,hr,H⟩ := shattered ∅
    exact (H 0).mp ⟨0,mem_univ _,Subsingleton.elim _ _⟩

end HomothetVC
end

section
namespace HomothetVC
open Set Finset Module Metric
open scoped InnerProductSpace

def metricBall {E : Type*} [MetricSpace E] (closed : Bool) (c : E) (r : ℝ) : Set E :=
  if closed then closedBall c r else ball c r

def BallShatters {E : Type*} [MetricSpace E] {n : ℕ} (closed : Bool) (x : Fin n→E) :=
  ∀ A : Set (Fin n),∃ c : E,∃ r : ℝ,∀ i,x i∈metricBall closed c r ↔ i∈A

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem unit_copy (c : E) {r : ℝ} (hr : 0<r) :
    copy (closedBall 0 1) c r=closedBall c r := by
  ext x
  rw [copy_inverse _ _ hr]
  change dist (r⁻¹ • (x-c)) 0≤1 ↔ dist x c≤r
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    ←div_eq_inv_mul,div_le_one hr,dist_eq_norm]

/-- Both open and closed balls of any positive-dimensional finite-dimensional
real normed space strictly shatter one more point than the dimension. -/
theorem norm_balls_lower [FiniteDimensional ℝ E] [Nontrivial E] (closed : Bool) :
    ∃ x : Fin (finrank ℝ E+1)→E, Function.Injective x ∧ BallShatters closed x := by
  have inner : (interior (closedBall (0:E) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0,mem_ball_self zero_lt_one⟩
  obtain ⟨p,inj,b,H⟩ := convex_body_shatters (convex_closedBall (0:E) 1) (isCompact_closedBall 0 1) inner
  refine ⟨p,inj,fun A => ?_⟩
  obtain ⟨v,_,rpos,h⟩ := H A univ Filter.univ_mem
  refine ⟨v.1,v.2,fun i => ?_⟩
  have pair := h i
  rw [unit_copy _ rpos,interior_closedBall _ rpos.ne',closure_closedBall] at pair
  cases closed
  · exact ⟨fun inside => by by_contra outside; exact pair.2 outside (ball_subset_closedBall inside),pair.1⟩
  · exact ⟨fun inside => by by_contra outside; exact pair.2 outside inside,
      fun hi => ball_subset_closedBall (pair.1 hi)⟩
end Normed

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def liftScore (c : E) (r : ℝ) : Dual ℝ (E×ℝ) :=
  (2:ℝ) • ((innerSL ℝ c).toLinearMap.comp (LinearMap.fst ℝ E ℝ))+
    (r*|r|-‖c‖^2) • LinearMap.snd ℝ E ℝ

theorem lift_eval (x c : E) (r : ℝ) : liftScore c r (x,1)-‖x‖^2=r*|r|-(dist x c)^2 := by
  change 2*⟪c,x⟫_ℝ+(r*|r|-‖c‖^2)*1-‖x‖^2=_
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_comm c x]
  ring

theorem signed_threshold {a r : ℝ} (ha : 0≤a) :
    (a≤r ↔ a^2≤r*|r|) ∧ (a<r ↔ a^2<r*|r|) := by
  by_cases hr : 0≤r
  · rw [abs_of_nonneg hr,←sq]
    exact ⟨(sq_le_sq₀ ha hr).symm,(sq_lt_sq₀ ha hr).symm⟩
  · have neg : r*|r|<0 := mul_neg_of_neg_of_pos (lt_of_not_ge hr) (abs_pos.mpr (by linarith))
    constructor <;> constructor <;> intro h <;> nlinarith [sq_nonneg a]

theorem score_separates (closed : Bool) {x a b : E} {r t : ℝ}
    (inA : x∈metricBall closed a r) (notB : x∉metricBall closed b t) :
    liftScore b t (x,1)<liftScore a r (x,1) := by
  have A := signed_threshold (a:=dist x a) (r:=r) dist_nonneg
  have B := signed_threshold (a:=dist x b) (r:=t) dist_nonneg
  have sa := lift_eval x a r
  have sb := lift_eval x b t
  cases closed
  · change dist x a<r at inA
    change ¬dist x b<t at notB
    linarith [A.2.mp inA,le_of_not_gt (fun e => notB (B.2.mpr e))]
  · change dist x a≤r at inA
    change ¬dist x b≤t at notB
    linarith [A.1.mp inA,lt_of_not_ge (fun e => notB (B.1.mpr e))]

theorem euclidean_upper [FiniteDimensional ℝ E] {n : ℕ} {p : Fin n→E} {closed : Bool}
    (h : BallShatters closed p) : n≤finrank ℝ E+1 := by
  classical
  let X := fun i => (p i,(1:ℝ))
  have li : LinearIndependent ℝ X := by
    apply Fintype.linearIndependent_iff.mpr
    intro k sum i
    by_contra ne
    let A := {j | 0<k j}
    obtain ⟨c,r,hA⟩ := h A
    obtain ⟨d,t,hB⟩ := h Aᶜ
    let L := liftScore c r-liftScore d t
    have pos (j) (nonzero : k j≠0) : 0<k j*L (X j) := by
      change 0<k j*(liftScore c r (p j,1)-liftScore d t (p j,1))
      rcases lt_or_gt_of_ne nonzero with neg|pos
      · have outside : j∉A := not_lt.mpr neg.le
        have inside := (hB j).mpr outside
        have notA : p j∉metricBall closed c r := fun e => outside ((hA j).mp e)
        exact mul_pos_of_neg_of_neg neg (sub_neg.mpr (score_separates closed inside notA))
      · have inside := (hA j).mpr pos
        have notB : p j∉metricBall closed d t := fun e => (hB j).mp e pos
        exact mul_pos pos (sub_pos.mpr (score_separates closed inside notB))
    have nonneg (j) : 0≤k j*L (X j) := by
      by_cases zero : k j=0
      · simp [zero]
      · exact (pos j zero).le
    have gt := Finset.sum_pos' (s:=univ) (fun j _ => nonneg j) ⟨i,mem_univ _,pos i ne⟩
    have eq := congrArg L sum
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at eq
    linarith
  have d := li.fintype_card_le_finrank
  simpa [Module.finrank_prod] using d

/-- Euclidean balls attain the uniform lower bound furnished by every norm. -/
theorem euclidean_exact (d : ℕ) (hd : 0<d) (closed : Bool) :
    (∃ p : Fin (d+1)→Euclid d,Function.Injective p ∧ BallShatters closed p) ∧
    (∀ n,∀ p : Fin n→Euclid d,BallShatters closed p → n≤d+1) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have dim : finrank ℝ (Euclid d)=d := finrank_euclideanSpace_fin
  constructor
  · have h := norm_balls_lower (E:=Euclid d) closed
    rwa [dim] at h
  · intro n p h
    exact (euclidean_upper h).trans_eq (congrArg (·+1) dim)

end Inner
end HomothetVC
end
