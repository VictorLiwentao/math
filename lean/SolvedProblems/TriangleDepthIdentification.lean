module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section

section
namespace TriangleDepthLaw
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped Topology

def linear (u x : ℝ × ℝ) := u.1*x.1+u.2*x.2
def half (u p : ℝ × ℝ) := {x | linear u x ≤ linear u p}

def depth (P : Measure (ℝ × ℝ)) (p : ℝ × ℝ) :=
  ⨅ v : sphere (0 : ℝ × ℝ) 1, P.real (half v p)

theorem depth_le (P : Measure (ℝ × ℝ)) (p u : ℝ × ℝ) (un : u ≠ 0) :
    depth P p ≤ P.real (half u p) := by
  have np := norm_pos_iff.mpr un
  let v := ‖u‖⁻¹ • u
  have mem : v ∈ sphere (0 : ℝ × ℝ) 1 := by simp [v,norm_smul,abs_of_pos np,np.ne']
  have eq : half v p = half u p := by
    ext x
    have e (y : ℝ × ℝ) : linear v y = ‖u‖⁻¹*linear u y := by simp [v,linear]; ring
    simp [half,e,mul_le_mul_iff_right₀ (inv_pos.mpr np)]
  rw [← eq]
  unfold depth
  have bdd : BddBelow (Set.range (fun w : sphere (0 : ℝ × ℝ) 1 => P.real (half w p))) := by
    refine ⟨0,?_⟩
    rintro b ⟨j,rfl⟩
    exact ENNReal.toReal_nonneg
  exact ciInf_le bdd ⟨v,mem⟩

def convexSupport (P : Measure (ℝ × ℝ)) := closure (convexHull ℝ P.support)

theorem linear_form (L : (ℝ × ℝ) →L[ℝ] ℝ) (x : ℝ × ℝ) :
    linear (L (1,0),L (0,1)) x = L x := by
  have repr : x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ) = x := by ext <;> simp
  conv_rhs => rw [← repr,map_add,map_smul,map_smul]
  simp [linear,mul_comm]

theorem positive_mem_convexSupport (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] {p : ℝ × ℝ}
    (dp : 0 < depth P p) : p ∈ convexSupport P := by
  by_contra out
  obtain ⟨L,t,lp,larger⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ P.support).closure isClosed_closure out
  let u := (L (1,0),L (0,1))
  have inc : P.support ⊆ convexSupport P := (subset_convexHull ℝ _).trans subset_closure
  have un : u ≠ 0 := by
    obtain ⟨x,xm⟩ := P.nonempty_support (NeZero.ne P)
    have lt := lp.trans (larger x (inc xm))
    have lform (y : ℝ × ℝ) : L y = linear u y := (linear_form L y).symm
    rw [lform,lform] at lt
    intro z
    simp [z,linear] at lt
  have zero : P (half u p) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [P.support_mem_ae] with x hx
    change ¬ linear u x ≤ linear u p
    rw [show linear u x = L x from linear_form L x,show linear u p = L p from linear_form L p]
    exact not_le_of_gt (lp.trans (larger x (inc hx)))
  have bound := depth_le P p u un
  simp [measureReal_def,zero] at bound
  linarith

theorem support_witness (P : Measure (ℝ × ℝ)) {p u : ℝ × ℝ} (hp : p ∈ interior (convexSupport P))
    (un : u ≠ 0) : ∃ x ∈ P.support, linear u x < linear u p := by
  by_contra! h
  let H := {x | linear u p ≤ linear u x}
  have i : convexSupport P ⊆ H := by
    apply closure_minimal _ (isClosed_le continuous_const (by unfold linear; fun_prop))
    apply convexHull_min _ _
    · exact h
    · intro x hx y hy a b a0 b0 one
      change linear u p ≤ linear u (a • x+b • y)
      have combine : linear u (a • x+b • y) = a*linear u x+b*linear u y := by simp [linear]; ring
      rw [combine]
      change linear u p ≤ linear u x at hx
      change linear u p ≤ linear u y at hy
      calc
        _ = a*linear u p+b*linear u p := by rw [← add_mul,one,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx a0) (mul_le_mul_of_nonneg_left hy b0)
  have c : Continuous (fun t : ℝ => p-t • u) := by fun_prop
  have nearby : ∀ᶠ t in 𝓝 (0:ℝ), p-t • u ∈ convexSupport P := by
    apply c.continuousAt.eventually
    simpa using mem_interior_iff_mem_nhds.mp hp
  obtain ⟨t,ok,pos⟩ := ((nearby.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  have normsq : 0 < u.1^2+u.2^2 := by
    by_contra! hn
    apply un
    ext <;> simp <;> nlinarith [sq_nonneg u.1,sq_nonneg u.2]
  have bad := i ok
  change linear u p ≤ linear u (p-t • u) at bad
  simp [linear] at bad
  nlinarith [mul_pos (show 0<t from pos) normsq]

theorem positive_inside (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] {p : ℝ × ℝ}
    (hp : p ∈ interior (convexSupport P)) : 0 < depth P p := by
  have compact := isCompact_sphere (0 : ℝ × ℝ) 1
  have nearby : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ u ∈ sphere (0 : ℝ × ℝ) 1, δ < P.real (half u p) := by
    apply compact.eventually_forall_of_forall_eventually
    intro v hv
    have vn : v ≠ 0 := by rintro rfl; simp at hv
    obtain ⟨x,xs,lt⟩ := support_witness P hp vn
    have op : IsOpen {a : (ℝ × ℝ) × (ℝ × ℝ) | linear a.1 a.2 < linear a.1 p} :=
      isOpen_lt (by unfold linear; fun_prop) (by unfold linear; fun_prop)
    obtain ⟨U,hU,V,hV,rect⟩ := mem_nhds_prod_iff.mp (op.mem_nhds (show (v,x) ∈ _ from lt))
    have mass := (Measure.mem_support_iff_forall x).mp xs V hV
    have realpos : 0 < P.real V := ENNReal.toReal_pos mass.ne' (measure_ne_top _ _)
    apply mem_nhds_prod_iff.mpr
    refine ⟨Iio (P.real V),Iio_mem_nhds realpos,U,hU,?_⟩
    rintro ⟨δ,u⟩ ⟨d,uv⟩
    apply lt_of_lt_of_le d
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro y yv
    exact (show linear u y < linear u p from rect (show (u,y) ∈ U ×ˢ V from ⟨uv,yv⟩)).le
  obtain ⟨δ,ok,pos⟩ := ((nearby.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  haveI : Nonempty (sphere (0 : ℝ × ℝ) 1) := ⟨⟨(1,0),by norm_num [Prod.norm_def]⟩⟩
  exact lt_of_lt_of_le (show 0 < δ from pos) (le_ciInf fun u => (ok u.val u.property).le)

theorem positive_depth_closure (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    (full : (interior (convexSupport P)).Nonempty) :
    closure {p | 0 < depth P p} = convexSupport P := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ h => positive_mem_convexSupport P h) isClosed_closure
  · have e := (convex_convexHull ℝ P.support).closure.closure_interior_eq_closure_of_nonempty_interior full
    have incl : interior (convexSupport P) ⊆ {p | 0 < depth P p} := fun _ h => positive_inside P h
    have bound := closure_mono incl
    unfold convexSupport at bound ⊢
    rwa [e,isClosed_closure.closure_eq] at bound

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set MeasureTheory
open scoped ENNReal
abbrev Plane := ℝ × ℝ

def tri (a b : ℝ) : Set Plane := {p | p.1 ∈ Icc 0 a ∧ p.2 ∈ Icc 0 (b*(1-p.1/a))}

theorem tri_measurable (a b : ℝ) : MeasurableSet (tri a b) := by
  exact (measurable_fst measurableSet_Icc).inter ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (by fun_prop)))

theorem area_triangle {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    volume (tri a b) = ENNReal.ofReal (a*b/2) := by
  let f (x : ℝ) := b*(1-x/a)
  have fc : Continuous f := by unfold f; fun_prop
  have fpos (x : ℝ) (hx : x ∈ Icc 0 a) : 0 ≤ f x := by
    exact mul_nonneg hb (sub_nonneg.mpr ((div_le_one ha).mpr hx.2))
  have slices (x : ℝ) : (volume : Measure ℝ) ((Prod.mk x) ⁻¹' tri a b) =
      (Icc 0 a).indicator (fun x => ENNReal.ofReal (f x)) x := by
    by_cases h : x ∈ Icc 0 a
    · have eq : (Prod.mk x) ⁻¹' tri a b = Icc 0 (f x) := by
        ext y
        change (x ∈ Icc 0 a ∧ y ∈ Icc 0 (f x)) ↔ y ∈ Icc 0 (f x)
        exact and_iff_right h
      rw [eq,Real.volume_Icc,Set.indicator_of_mem h,sub_zero]
    · have eq : (Prod.mk x) ⁻¹' tri a b = ∅ := by
        ext y
        change (x ∈ Icc 0 a ∧ y ∈ Icc 0 (f x)) ↔ False
        exact iff_false_intro (fun e => h e.1)
      rw [eq,measure_empty,Set.indicator_of_notMem h]
  rw [Measure.volume_eq_prod,Measure.prod_apply (tri_measurable a b)]
  simp_rw [slices]
  rw [lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal
    (fc.integrableOn_Icc) ((ae_restrict_mem measurableSet_Icc).mono fpos)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha.le]
  change ∫ x in 0..a, b*(1-x/a) = a*b/2
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 a := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => x/a) volume 0 a := (show Continuous (fun x : ℝ => x/a) by fun_prop).intervalIntegrable 0 a
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const,intervalIntegral.integral_div,integral_id]
  field_simp
  ring

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set MeasureTheory
open scoped ENNReal

def domain : Set Plane := tri 1 1
def uniform : Measure Plane := (2 : ℝ≥0∞) • volume.restrict domain

theorem mem_domain (p : Plane) : p ∈ domain ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1 := by
  simp only [domain,tri,Set.mem_setOf_eq,mem_Icc,div_one,one_mul]
  constructor <;> rintro ⟨h1,h2,h3⟩
  · exact ⟨h1.1,h2,by linarith⟩
  · exact ⟨⟨h1,by linarith⟩,h2,by linarith⟩

instance uniform_probability : IsProbabilityMeasure uniform := by
  constructor
  have k := area_triangle (a:=1) (b:=1) (by norm_num) (by norm_num)
  norm_num [uniform,domain,k,Measure.smul_apply]
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]; norm_num

theorem uniform_mass {S : Set Plane} (hs : MeasurableSet S) :
    uniform S = 2 * volume (S ∩ domain) := by simp [uniform,Measure.smul_apply,Measure.restrict_apply hs]

def swapYZ (p : Plane) : Plane := (p.1,1-p.1-p.2)
def swapXY (p : Plane) : Plane := (p.2,p.1)

theorem volume_swapYZ : MeasurePreserving swapYZ (volume : Measure Plane) volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (show Measurable (Function.uncurry (fun (a b : ℝ) => 1-a-b)) by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun a => ((volume : Measure ℝ).measurePreserving_sub_left (1-a)).map_eq)

theorem volume_swapXY : MeasurePreserving swapXY (volume : Measure Plane) volume := by
  rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap

theorem pre_domain_YZ : swapYZ ⁻¹' domain = domain := by
  ext x
  change swapYZ x ∈ domain ↔ x ∈ domain
  rw [mem_domain,mem_domain]
  simp only [swapYZ]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,by linarith,by linarith⟩

theorem pre_domain_XY : swapXY ⁻¹' domain = domain := by
  ext x
  change swapXY x ∈ domain ↔ x ∈ domain
  rw [mem_domain,mem_domain]
  simp only [swapXY]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h2,h1,by linarith⟩

theorem preserving {f : Plane → Plane} (hv : MeasurePreserving f volume volume)
    (mapD : f ⁻¹' domain = domain) : MeasurePreserving f uniform uniform := by
  constructor
  · exact hv.measurable
  · apply Measure.ext
    intro S hs
    rw [Measure.map_apply hv.measurable hs,uniform_mass (hv.measurable hs),uniform_mass hs,← mapD,
      ← preimage_inter]
    rw [mapD,hv.measure_preimage (s:=S ∩ domain) (hs.inter (tri_measurable 1 1)).nullMeasurableSet]

theorem cut_area {a b t : ℝ} (at0 : 0 < a) (bt0 : 0 < b) (ht : 0 < t) (ta : t ≤ a) (tb : t ≤ b) :
    uniform {p : Plane | a*p.1+b*p.2 ≤ t} = ENNReal.ofReal (t^2/(a*b)) := by
  have A : 0 < t/a := div_pos ht at0
  have B : 0 < t/b := div_pos ht bt0
  have eq : {p : Plane | a*p.1+b*p.2 ≤ t} ∩ domain = tri (t/a) (t/b) := by
    ext p
    change (a*p.1+b*p.2 ≤ t ∧ p ∈ domain) ↔ p.1 ∈ Icc 0 (t/a) ∧ p.2 ∈ Icc 0 (t/b*(1-p.1/(t/a)))
    rw [mem_domain]
    have line : p.2 ≤ t/b*(1-p.1/(t/a)) ↔ a*p.1+b*p.2 ≤ t := by
      have eqn : t/b*(1-p.1/(t/a)) = (t-a*p.1)/b := by field_simp <;> ring
      rw [eqn,le_div_iff₀ bt0]; constructor <;> intro h <;> linarith
    simp only [mem_Icc,line]
    constructor
    · rintro ⟨mass,x,y,xy⟩
      exact ⟨⟨x,(le_div_iff₀ at0).mpr (by nlinarith [mul_nonneg bt0.le y])⟩,y,mass⟩
    · rintro ⟨⟨x,xa⟩,y,mass⟩
      exact ⟨mass,x,y,by nlinarith [mul_nonneg (sub_nonneg.mpr ta) x,mul_nonneg (sub_nonneg.mpr tb) y]⟩
  rw [uniform_mass (measurableSet_le (by fun_prop) measurable_const),eq,area_triangle A B.le,
    ← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp <;> ring

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped Topology

theorem depth_map_le (P : Measure Plane) (f v : Plane → Plane) (mf : Measurable f)
    (nz : ∀ u, u ≠ 0 → v u ≠ 0) (pull : ∀ u x y, linear u (f x) ≤ linear u (f y) ↔ linear (v u) x ≤ linear (v u) y)
    (p : Plane) : depth P p ≤ depth (P.map f) (f p) := by
  haveI : Nonempty (sphere (0 : Plane) 1) := ⟨⟨(1,0),by norm_num [Prod.norm_def]⟩⟩
  apply le_ciInf
  intro u
  have nonzero : u.val ≠ 0 := by intro e; have h := u.property; simp [e] at h
  have eq : f ⁻¹' half u (f p) = half (v u) p := Set.ext fun x => pull u x p
  rw [measureReal_def,Measure.map_apply mf (show MeasurableSet (half u (f p)) from measurableSet_le (by unfold linear; fun_prop) measurable_const),eq]
  exact depth_le P p (v u) (nz u nonzero)

theorem invol_depth (P : Measure Plane) (f v : Plane → Plane) (mf : Measurable f) (inv : Function.Involutive f)
    (nz : ∀ u, u ≠ 0 → v u ≠ 0) (pull : ∀ u x y, linear u (f x) ≤ linear u (f y) ↔ linear (v u) x ≤ linear (v u) y)
    (p : Plane) : depth (P.map f) (f p) = depth P p := by
  apply le_antisymm _ (depth_map_le P f v mf nz pull p)
  have h := depth_map_le (P.map f) f v mf nz pull (f p)
  simpa only [Measure.map_map mf mf,show f ∘ f = id from funext inv,Measure.map_id,inv p] using h

def locallyEqual (Q : Measure Plane) (p : Plane) := ∃ O : Set Plane, IsOpen O ∧ p ∈ O ∧ Q.restrict O = uniform.restrict O

theorem local_map_back {Q : Measure Plane} {f : Plane → Plane} (cf : Continuous f) (inv : Function.Involutive f)
    (pres : MeasurePreserving f uniform uniform) {p : Plane} (h : locallyEqual (Q.map f) (f p)) : locallyEqual Q p := by
  obtain ⟨O,op,mem,eq⟩ := h
  refine ⟨f ⁻¹' O,op.preimage cf,mem,?_⟩
  conv_rhs at eq => rw [←pres.map_eq]
  rw [Measure.restrict_map cf.measurable op.measurableSet,Measure.restrict_map cf.measurable op.measurableSet] at eq
  have b := congrArg (fun ρ : Measure Plane => ρ.map f) eq
  simpa only [Measure.map_map cf.measurable cf.measurable,show f ∘ f = id from funext inv,Measure.map_id] using b

theorem xy_invol : Function.Involutive swapXY := fun _ => rfl
theorem yz_invol : Function.Involutive swapYZ := by intro x; ext <;> dsimp [swapYZ] <;> ring
theorem xy_cont : Continuous swapXY := by unfold swapXY; fun_prop
theorem yz_cont : Continuous swapYZ := by unfold swapYZ; fun_prop

theorem xy_depth (Q : Measure Plane) (x : Plane) : depth (Q.map swapXY) (swapXY x) = depth Q x := by
  apply invol_depth Q _ swapXY xy_cont.measurable xy_invol
  · intro u h e
    apply h
    change u = ((0,0):Plane)
    simpa [swapXY] using congrArg swapXY e
  · intro u p q; simp [linear,swapXY,add_comm]

theorem yz_depth (Q : Measure Plane) (x : Plane) : depth (Q.map swapYZ) (swapYZ x) = depth Q x := by
  apply invol_depth Q _ (fun u => (u.1-u.2,-u.2)) yz_cont.measurable yz_invol
  · intro u h e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    dsimp at a b
    apply h
    change u=((0,0):Plane)
    exact Prod.ext (show u.1=0 by linarith) (show u.2=0 by linarith)
  · intro u p q
    simp only [linear,swapYZ]
    constructor <;> intro h <;> linarith

theorem compatible_map {Q : Measure Plane} {f : Plane → Plane} (inv : Function.Involutive f)
    (pres : MeasurePreserving f uniform uniform) (depths : ∀ (P : Measure Plane) x, depth (P.map f) (f x) = depth P x)
    (deq : ∀ x, depth Q x = depth uniform x) : ∀ x, depth (Q.map f) x = depth uniform x := by
  intro x
  have h := depths Q (f x)
  have p := depths uniform (f x)
  rw [pres.map_eq,inv x] at p
  simpa [inv x,deq,p] using h

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw

/-- A cap that isolates one vertex has area at least four times the product of the two
opposite barycentric coordinates. -/
theorem single_cap_bound {a b y z : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4*y*z ≤ (a*y+b*z)^2/(a*b) := by
  apply (le_div_iff₀ (mul_pos ha hb)).mpr
  nlinarith [sq_nonneg (a*y-b*z)]

/-- Complementary two-vertex caps cannot improve on the smallest candidate product. Here s
is the ratio of the two positive coordinate gaps of the excluded top vertex. -/
theorem double_cap_bound {x y z m s : ℝ} (xp : 0<x) (yp : 0<y) (zp : 0<z)
    (total : x+y+z=1) (mx : m≤x*z) (my : m≤y*z) (spos : 0 < s) (su : s≤1)
    (admissible : x+y*s ≤ s) : 4*m ≤ 1-(x+y*s)^2/s := by
  let a := x/(1-y)
  have ny : 0<1-y := by linarith
  have aeq : a*(1-y)=x := by dsimp [a]; field_simp
  have au : a<1 := by dsimp [a]; apply (div_lt_one ny).mpr; linarith
  have al : a≤s := by dsimp [a]; apply (div_le_iff₀ ny).mpr; linarith
  have ap : 0<a := div_pos xp ny
  have e1 : (x+y)^2 ≤ 1-4*m := by
    nlinarith [sq_nonneg z,show (x+y)^2=(1-z)^2 by rw [show x+y=1-z by linarith]]
  have e2 : 4*m ≤ 1-a := by
    have h : 4*m*(1-y) ≤ z := calc
      4*m*(1-y) ≤ 4*(y*z)*(1-y) := by gcongr
      _ ≤ z := by nlinarith [mul_nonneg zp.le (sq_nonneg (2*y-1))]
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_right bad ny]
  have low : (x+y*a)^2 ≤ a*(1-4*m) := by
    have e : x+y*a=a := by linarith
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left e2 ap.le]
  have quad :
      (1-s)*(a*(1-4*m)-(x+y*a)^2)+(s-a)*(1-4*m-(x+y)^2)
       +(1-s)*(s-a)*(1-a)*y^2 =
      (1-a)*(s*(1-4*m)-(x+y*s)^2) := by ring
  have posprod : 0 ≤ (1-a)*(s*(1-4*m)-(x+y*s)^2) := by
    rw [← quad]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr low))
      (mul_nonneg (by linarith) (sub_nonneg.mpr e1))) (by positivity)
  have mid := nonneg_of_mul_nonneg_right posprod (sub_pos.mpr au)
  have ratio : (x+y*s)^2/s ≤ 1-4*m := (div_le_iff₀ spos).mpr (by linarith)
  linarith

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set MeasureTheory
open scoped ENNReal

def score (a b c : ℝ) (p : Plane) := a*(1-p.1-p.2)+b*p.1+c*p.2
def tail (a b c t : ℝ) := uniform.real {p | score a b c p ≤ t}
@[fun_prop] theorem continuous_score (a b c : ℝ) : Continuous (score a b c) := by unfold score; fun_prop

theorem tail_swap_12 (a b c t : ℝ) : tail a b c t = tail a c b t := by
  have m := (preserving volume_swapXY pre_domain_XY).measure_preimage (s:={p | score a b c p ≤ t})
    (isClosed_le (continuous_score a b c) continuous_const).measurableSet.nullMeasurableSet
  have s : swapXY ⁻¹' {p | score a b c p ≤ t} = {p | score a c b p ≤ t} := by
    ext p
    change score a b c (swapXY p) ≤ t ↔ score a c b p ≤ t
    have eq : score a b c (swapXY p) = score a c b p := by unfold swapXY score; ring
    rw [eq]
  rw [s] at m
  exact (congrArg ENNReal.toReal m).symm

theorem tail_swap_02 (a b c t : ℝ) : tail a b c t = tail c b a t := by
  have m := (preserving volume_swapYZ pre_domain_YZ).measure_preimage (s:={p | score a b c p ≤ t})
    (isClosed_le (continuous_score a b c) continuous_const).measurableSet.nullMeasurableSet
  have s : swapYZ ⁻¹' {p | score a b c p ≤ t} = {p | score c b a p ≤ t} := by
    ext p
    change score a b c (swapYZ p) ≤ t ↔ score c b a p ≤ t
    have eq : score a b c (swapYZ p) = score c b a p := by unfold swapYZ score; ring
    rw [eq]
  rw [s] at m
  exact (congrArg ENNReal.toReal m).symm

theorem tail_one_vertex {a b c t : ℝ} (at0 : a < t) (tb : t ≤ b) (tc : t ≤ c) :
    tail a b c t = (t-a)^2/((b-a)*(c-a)) := by
  have eq : {x : Plane | score a b c x ≤ t} = {x : Plane | (b-a)*x.1+(c-a)*x.2 ≤ t-a} := by
    ext x; change score a b c x ≤ t ↔ _; unfold score; constructor <;> intro h <;> dsimp at * <;> linarith
  unfold tail
  rw [measureReal_def,eq,cut_area (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    ENNReal.toReal_ofReal]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))

theorem no_chord_mass {a b c t : ℝ} (ac : a ≠ c) : uniform {p | score a b c p = t} = 0 := by
  let D := {p : Plane | score a b c p = t}
  have md : MeasurableSet D := (continuous_score a b c).measurable (measurableSet_singleton t)
  have sub (x : ℝ) : (Prod.mk x) ⁻¹' D ⊆ {(t-a-(b-a)*x)/(c-a)} := by
    intro y h
    change score a b c (x,y) = t at h
    apply (eq_div_iff (sub_ne_zero.mpr ac.symm)).mpr
    dsimp [score] at h
    linarith
  have null : volume D = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_apply md]
    simp only [measure_mono_null (sub _) (measure_singleton _),lintegral_zero]
  change uniform D = 0
  rw [uniform_mass md,measure_mono_null inter_subset_left null,mul_zero]

theorem tail_flip {a b c t : ℝ} (ac : a ≠ c) :
    tail a b c t + tail (-a) (-b) (-c) (-t) = 1 := by
  let S := {x | score a b c x ≤ t}
  have eq : {x | score (-a) (-b) (-c) x ≤ -t} =ᵐ[uniform] Sᶜ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (no_chord_mass (t:=t) (b:=b) ac)] with x hx
    change (score (-a) (-b) (-c) x ≤ -t) = (¬score a b c x ≤ t)
    change score a b c x ≠ t at hx
    have neg : score (-a) (-b) (-c) x = -(score a b c x) := by unfold score; ring
    rw [neg]
    apply propext
    constructor <;> intro z <;> rcases lt_or_gt_of_ne hx with h | h <;> linarith
  have e := measure_congr eq
  change uniform.real S + _ = 1
  have r := congrArg ENNReal.toReal e
  rw [show tail (-a) (-b) (-c) (-t) = uniform.real Sᶜ from r]
  simpa using measureReal_add_measureReal_compl (μ:=uniform) (measurableSet_le (continuous_score a b c).measurable measurable_const)

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set MeasureTheory

theorem ordered_lower {a b c x y z m : ℝ} (ab : a≤b) (bc : b≤c) (xp : 0<x) (yp : 0<y) (zp : 0<z)
    (sum : x+y+z=1) (mxy : m ≤ x*y) (myz : m≤y*z) (mxz : m≤x*z) :
    4*m ≤ tail a b c (x*a+y*b+z*c) := by
  let t := x*a+y*b+z*c
  have loweq : t-a = (b-a)*y+(c-a)*z := by dsimp [t]; nlinarith [congrArg (·*a) sum]
  have hieq : c-t = (c-a)*x+(c-b)*y := by dsimp [t]; nlinarith [congrArg (·*c) sum]
  rcases eq_or_lt_of_le (ab.trans bc) with same | ac
  · have ae : b=a := le_antisymm (same ▸ bc) ab
    subst c
    subst b
    have h : t=a := by linarith
    change _ ≤ tail a a a t
    have all : {p | score a a a p ≤ a} = univ := by ext p; simp [score]; ring_nf; rfl
    rw [h,tail,all,probReal_univ]
    nlinarith [sq_nonneg (x-y),sq_nonneg z]
  have lo : a<t := by nlinarith [mul_nonneg (sub_nonneg.mpr ab) yp.le,mul_pos (sub_pos.mpr ac) zp]
  have hi : t<c := by nlinarith [mul_nonneg (sub_nonneg.mpr bc) yp.le,mul_pos (sub_pos.mpr ac) xp]
  change _ ≤ tail a b c t
  by_cases small : t ≤ b
  · rw [tail_one_vertex lo small hi.le,loweq]
    have k := single_cap_bound (y:=y) (z:=z) (sub_pos.mpr (lo.trans_le small)) (sub_pos.mpr ac)
    linarith
  · have bt := lt_of_not_ge small
    have flip := tail_flip (b:=b) (t:=t) ac.ne
    rw [tail_swap_02 (-a) (-b) (-c),tail_one_vertex (a:=-c) (b:=-b) (c:=-a) (t:=-t) (by linarith) (by linarith) (by linarith)] at flip
    let s := (c-b)/(c-a)
    have hca := sub_pos.mpr ac
    have hcb := sub_pos.mpr (bt.trans hi)
    have sp : 0 < s := div_pos hcb hca
    have su : s ≤ 1 := (div_le_one hca).mpr (by linarith)
    have se : s*(c-a)=c-b := by dsimp [s]; field_simp
    have d : c-t=(c-a)*(x+y*s) := by rw [hieq]; nlinarith [congrArg (·*y) se]
    have ad : x+y*s ≤ s := by
      apply (mul_le_mul_iff_right₀ hca).mp
      nlinarith
    have lower := double_cap_bound xp yp zp sum mxz myz sp su ad
    have eq : (-t - -c)^2/((-b - -c)*(-a - -c)) = (x+y*s)^2/s := by
      have e : -t - -c = c-t := by ring
      rw [e,d,show -b - -c = c-b by ring,show -a - -c=c-a by ring,←se]
      field_simp [hca.ne',sp.ne'] <;> ring
    rw [eq] at flip
    linarith

theorem all_lower {a b c x y z m : ℝ} (xp : 0<x) (yp : 0<y) (zp : 0<z)
    (sum : x+y+z=1) (mxy : m ≤ x*y) (myz : m≤y*z) (mxz : m≤x*z) :
    4*m ≤ tail a b c (x*a+y*b+z*c) := by
  have perm : a ≤ b ∧ b ≤ c ∨ a ≤ c ∧ c ≤ b ∨ b ≤ a ∧ a ≤ c ∨ b ≤ c ∧ c ≤ a ∨
      c ≤ a ∧ a ≤ b ∨ c ≤ b ∧ b ≤ a := by
    rcases le_total a b with h | h <;> rcases le_total b c with g | g <;> rcases le_total a c with f | f <;> tauto
  rcases perm with hs | hs | hs | hs | hs | hs
  · have k := ordered_lower (x:=x) (y:=y) (z:=z) (m:=m) hs.1 hs.2 xp yp zp (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
    convert k using 2 <;> ring
  · rw [tail_swap_12 a b c]
    have k := ordered_lower (x:=x) (y:=z) (z:=y) (m:=m) hs.1 hs.2 xp zp yp (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
    convert k using 2 <;> ring
  · rw [tail_swap_02 a b c,tail_swap_12 c b a,tail_swap_02 c a b]
    have k := ordered_lower (x:=y) (y:=x) (z:=z) (m:=m) hs.1 hs.2 yp xp zp (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
    convert k using 2 <;> ring
  · rw [tail_swap_12 a b c,tail_swap_02 a c b]
    have k := ordered_lower (x:=y) (y:=z) (z:=x) (m:=m) hs.1 hs.2 yp zp xp (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
    convert k using 2 <;> ring
  · rw [tail_swap_02 a b c,tail_swap_12 c b a]
    have k := ordered_lower (x:=z) (y:=x) (z:=y) (m:=m) hs.1 hs.2 zp xp yp (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
    convert k using 2 <;> ring
  · rw [tail_swap_02 a b c]
    have k := ordered_lower (x:=z) (y:=y) (z:=x) (m:=m) hs.1 hs.2 zp yp xp (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
    convert k using 2 <;> ring

theorem depth_vertex_sector (p : Plane) (spos : 0<p.1) (tpos : 0<p.2)
    (xs : p.1 ≤ 1-p.1-p.2) (xt : p.2 ≤ 1-p.1-p.2) :
    depth uniform p = 4*p.1*p.2 := by
  have xp : 0<1-p.1-p.2 := spos.trans_le xs
  have s2 : 2*p.1 < 1 := by linarith
  have t2 : 2*p.2 < 1 := by linarith
  haveI : Nonempty (Metric.sphere (0 : Plane) 1) := ⟨⟨(1,0),by norm_num [Prod.norm_def]⟩⟩
  apply le_antisymm
  · let u : Plane := ((2*p.1)⁻¹,(2*p.2)⁻¹)
    have un : u ≠ 0 := by
      intro h
      have := congrArg Prod.fst h
      change (2*p.1)⁻¹ = 0 at this
      exact (inv_ne_zero (by positivity)) this
    have v := depth_le uniform p u un
    have val : linear u p = 1 := by unfold linear u; field_simp; ring
    have cutoff : half u p = {z | score 0 u.1 u.2 z ≤ 1} := by
      ext q; change linear u q ≤ linear u p ↔ _; rw [val]; simp [score,linear]
    rw [cutoff] at v
    change _ ≤ tail 0 u.1 u.2 1 at v
    have a : 1 ≤ u.1 := by change 1≤(2*p.1)⁻¹; exact (one_le_inv₀ (by positivity)).mpr s2.le
    have b : 1 ≤ u.2 := by change 1≤(2*p.2)⁻¹; exact (one_le_inv₀ (by positivity)).mpr t2.le
    rw [tail_one_vertex (by norm_num) a b] at v
    convert v using 1 <;> dsimp [u] <;> field_simp <;> ring
  · apply le_ciInf
    intro u
    have t := all_lower (a:=0) (b:=u.val.1) (c:=u.val.2) (m:=p.1*p.2) xp spos tpos
      (by ring) (by nlinarith [mul_nonneg (sub_nonneg.mpr xt) spos.le]) le_rfl
      (by nlinarith [mul_nonneg (sub_nonneg.mpr xs) tpos.le])
    simpa [tail,half,score,linear,mul_comm,mul_left_comm,mul_assoc] using t

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped Topology

@[fun_prop] theorem continuous_linear_eval : Continuous (fun a : (ℝ × ℝ) × (ℝ × ℝ) => linear a.1 a.2) := by
  unfold linear
  fun_prop

/-- At a smooth exposed boundary point of a halfspace-depth region, every parallel
strictly smaller closed cap has mass at most the level, including for laws with atoms.
A limiting sequence of halfspaces at exterior queries recovers the supporting normal. -/
theorem contact_upper (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] {K : Set (ℝ × ℝ)}
    (hk : IsCompact K) (full : ∀ᵐ x ∂P, x ∈ K) (p w : ℝ × ℝ) (α : ℝ)
    (y : ℕ → ℝ × ℝ) (conv : Tendsto y atTop (𝓝 p)) (outside : ∀ n, depth P (y n) < α)
    (normal : ∀ u ∈ sphere (0 : ℝ × ℝ) 1, (∀ r, α ≤ depth P r → linear u p ≤ linear u r) →
      ∃ k > (0:ℝ), ∀ r, linear u r = k*linear w r) {c : ℝ} (small : c < linear w p) :
    P.real {x | linear w x ≤ c} ≤ α := by
  haveI : Nonempty (sphere (0 : ℝ × ℝ) 1) := ⟨⟨(1,0),by norm_num [Prod.norm_def]⟩⟩
  have pick (n : ℕ) : ∃ u : sphere (0 : ℝ × ℝ) 1, P.real (half u (y n)) < α :=
    exists_lt_of_ciInf_lt (outside n)
  choose v vr using pick
  obtain ⟨u,us,φ,mono,vl⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).tendsto_subseq (fun n => (v n).property)
  have both : Tendsto (fun n => ((v (φ n)).val,y (φ n))) atTop (𝓝 (u,p)) :=
    vl.prodMk_nhds (conv.comp mono.tendsto_atTop)
  have val : Tendsto (fun n => linear (v (φ n)) (y (φ n))) atTop (𝓝 (linear u p)) :=
    continuous_linear_eval.continuousAt.tendsto.comp both
  have inward (r : ℝ × ℝ) (hr : α ≤ depth P r) : linear u p ≤ linear u r := by
    have cts : Continuous (fun j : ℝ × ℝ => linear j r) := by unfold linear; fun_prop
    apply le_of_tendsto_of_tendsto' val (cts.continuousAt.tendsto.comp vl)
    intro n
    by_contra! bad
    have inc : half (v (φ n)) r ⊆ half (v (φ n)) (y (φ n)) := fun _ h => le_trans h bad.le
    have nz : (v (φ n)).val ≠ 0 := by
      intro e
      have h := (v (φ n)).property
      simp [e] at h
    exact (not_lt_of_ge ((hr.trans (depth_le P r _ nz)).trans (measureReal_mono inc (measure_ne_top _ _)))) (vr (φ n))
  obtain ⟨k,kp,eq⟩ := normal u us inward
  let S := {x | linear w x ≤ c}
  have comp : IsCompact (K ∩ S) := hk.inter_right (isClosed_le (by unfold linear; fun_prop) continuous_const)
  have cts : Continuous (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => linear z.1.1 z.2-linear z.1.1 z.1.2) := by
    unfold linear; fun_prop
  have inc : ∀ᶠ a : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (u,p), ∀ x ∈ K ∩ S, linear a.1 x ≤ linear a.1 a.2 := by
    apply comp.eventually_forall_of_forall_eventually
    intro x hx
    have strict : linear u x-linear u p < 0 := sub_neg.mpr (by
      rw [eq,eq]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hx.2 small) kp)
    filter_upwards [cts.continuousAt.eventually (gt_mem_nhds strict)] with a h
    exact (sub_neg.mp h).le
  obtain ⟨n,hn⟩ := (both.eventually inc).exists
  have same : S =ᵐ[P] K ∩ S := by filter_upwards [full] with x hx; simp [hx]
  calc
    P.real S = P.real (K ∩ S) := measureReal_congr same
    _ ≤ P.real (half (v (φ n)) (y (φ n))) := measureReal_mono (fun x hx => hn x hx) (measure_ne_top _ _)
    _ ≤ α := (vr _).le

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped Topology

def sector : Set Plane := {p | 0<p.1 ∧ 0<p.2 ∧ p.1<1-p.1-p.2 ∧ p.2<1-p.1-p.2}

theorem sector_open : IsOpen sector :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_fst (by fun_prop)).inter (isOpen_lt continuous_snd (by fun_prop))))

theorem sector_depth {p : Plane} (hp : p ∈ sector) : depth uniform p = 4*p.1*p.2 :=
  depth_vertex_sector p hp.1 hp.2.1 hp.2.2.1.le hp.2.2.2.le

theorem sector_scale {p : Plane} (hp : p ∈ sector) {v : ℝ} (vpos : 0<v) (vl : v≤1) :
    (v*p.1,v*p.2) ∈ sector := by
  obtain ⟨a,b,c,d⟩ := hp
  refine ⟨mul_pos vpos a,mul_pos vpos b,?_,?_⟩
  · change v*p.1 < 1-v*p.1-v*p.2
    nlinarith [mul_pos vpos (sub_pos.mpr c)]
  · change v*p.2 < 1-v*p.1-v*p.2
    nlinarith [mul_pos vpos (sub_pos.mpr d)]

theorem contact_sector (P : Measure Plane) [IsProbabilityMeasure P] {K : Set Plane}
    (hk : IsCompact K) (full : ∀ᵐ x ∂P, x ∈ K) (deq : ∀ p, depth P p = depth uniform p)
    (p u : Plane) (hp : p ∈ sector) (ua : 0 < u.1) (ub : 0 < u.2) (parallel : u.1*p.1=u.2*p.2)
    {c : ℝ} (small : c < linear u p) : P.real {x | linear u x ≤ c} ≤ 4*p.1*p.2 := by
  have sm := hp.1
  have tm := hp.2.1
  have endpt : p.1 ∈ closure (Ioo 0 p.1) := by rw [closure_Ioo (ne_of_lt sm)]; exact ⟨sm.le,le_rfl⟩
  obtain ⟨z,zok,zl⟩ := mem_closure_iff_seq_limit.mp endpt
  let y (n:ℕ) : Plane := (z n,p.2)
  have inside (n : ℕ) : y n ∈ sector := by
    obtain ⟨zs,zz⟩ := zok n
    have h1 := hp.2.2.1; have h2 := hp.2.2.2
    change 0<z n ∧ 0<p.2 ∧ z n<1-z n-p.2 ∧ p.2<1-z n-p.2
    exact ⟨zs,tm,by linarith,by linarith⟩
  apply contact_upper P hk full p u (4*p.1*p.2) y (zl.prodMk_nhds tendsto_const_nhds) _ _ small
  · intro n
    rw [deq,sector_depth (inside n)]
    change 4*z n*p.2 < 4*p.1*p.2
    nlinarith [mul_pos (sub_pos.mpr (zok n).2) tm]
  · intro v vmem side
    let g (r : ℝ) : Plane := (r,p.1*p.2/r)
    have base : g p.1=p := by ext <;> dsimp [g] <;> field_simp
    have cv : ContinuousAt g p.1 := by unfold g; fun_prop (disch := exact sm.ne')
    have localmin : IsLocalMin (fun r => linear v (g r)) p.1 := by
      filter_upwards [cv.eventually (base ▸ sector_open.mem_nhds hp), lt_mem_nhds sm] with r good rn
      rw [base]
      apply side
      rw [deq,sector_depth good]
      dsimp [g]
      apply le_of_eq
      field_simp <;> ring
    have dd : HasDerivAt (fun r => linear v (g r)) (v.1+v.2*(-(p.1*p.2)/(p.1)^2)) p.1 := by
      have f := ((hasDerivAt_id p.1).const_mul v.1).add
        (((hasDerivAt_const p.1 (p.1*p.2)).div (hasDerivAt_id p.1) sm.ne').const_mul v.2)
      simpa only [Pi.add_def,Pi.div_apply,zero_mul,one_mul,mul_one,zero_sub,Pow.pow,id_eq,g,linear] using f
    have tangent := localmin.deriv_eq_zero
    rw [dd.deriv] at tangent
    have rel : v.1*p.1=v.2*p.2 := by field_simp at tangent; nlinarith [mul_self_pos.mpr sm.ne']
    have cont : Continuous (fun r : ℝ => (r,p.2)) := continuous_id.prodMk continuous_const
    have incl : ∀ᶠ b in 𝓝 p.1, (b,p.2) ∈ sector := cont.continuousAt.preimage_mem_nhds (x:=p.1) (sector_open.mem_nhds hp)
    obtain ⟨b,belongs,up⟩ := ((incl.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s:=Ioi p.1))).exists
    have e := side (b,p.2) (by rw [deq,sector_depth belongs]; change 4*p.1*p.2 ≤ 4*b*p.2
                               nlinarith [mul_pos (sub_pos.mpr (show p.1<b from up)) tm])
    have vn : 0<v.1 := by
      by_contra! neg
      have eqzero : v.1=0 := by
        apply le_antisymm neg
        by_contra! bad
        dsimp [linear] at e
        nlinarith [mul_neg_of_neg_of_pos bad (sub_pos.mpr (show p.1<b from up))]
      have z2 : v.2=0 := by rw [eqzero,zero_mul] at rel; exact (mul_eq_zero.mp rel.symm).resolve_right tm.ne'
      have vz : v=0 := Prod.ext eqzero z2
      simp [vz] at vmem
    refine ⟨v.1/u.1, div_pos vn ua,?_⟩
    intro x
    have proportional : v.2*u.1=v.1*u.2 := by
      apply mul_right_cancel₀ tm.ne'
      nlinarith [congrArg (·*u.1) rel,congrArg (·*v.1) parallel]
    dsimp [linear]
    field_simp
    nlinarith [congrArg (·*x.2) proportional]

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set Filter Metric MeasureTheory TopologicalSpace
open scoped Topology

theorem domain_closed : IsClosed domain := by
  have eq : domain = {p : Plane | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1} := Set.ext mem_domain
  rw [eq]
  exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem domain_compact : IsCompact domain := by
  apply ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).of_isClosed_subset domain_closed
  intro p hp
  obtain ⟨x,y,h⟩ := (mem_domain p).mp hp
  exact ⟨⟨x,by linarith⟩,⟨y,by linarith⟩⟩

theorem domain_convex : Convex ℝ domain := by
  intro p hp q hq a b ap bp eq
  obtain ⟨px,py,psum⟩ := (mem_domain p).mp hp
  obtain ⟨qx,qy,qsum⟩ := (mem_domain q).mp hq
  apply (mem_domain _).mpr
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  refine ⟨by positivity,by positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left psum ap,mul_le_mul_of_nonneg_left qsum bp]

theorem ae_uniform_domain : ∀ᵐ x ∂uniform, x ∈ domain :=
  (ae_restrict_mem domain_closed.measurableSet).filter_mono (Measure.ae_smul_measure_le _)

theorem competitor_inside (Q : Measure Plane) [IsProbabilityMeasure Q] (eq : ∀ p, depth Q p = depth uniform p) :
    ∀ᵐ x ∂Q, x ∈ domain := by
  have inside : convexSupport uniform ⊆ domain := by
    apply closure_minimal _ domain_closed
    exact convexHull_min (Measure.support_subset_of_isClosed domain_closed ae_uniform_domain) domain_convex
  let U : Set Plane := {p | 0<p.1 ∧ 0<p.2 ∧ p.1<1-p.1-p.2 ∧ p.2<1-p.1-p.2}
  have op : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter ((isOpen_lt continuous_fst (by fun_prop)).inter
      (isOpen_lt continuous_snd (by fun_prop))))
  have sub : U ⊆ convexSupport Q := by
    intro y hy
    apply positive_mem_convexSupport Q
    rw [eq,depth_vertex_sector y hy.1 hy.2.1 hy.2.2.1.le hy.2.2.2.le]
    exact mul_pos (mul_pos (by norm_num) hy.1) hy.2.1
  have full : (interior (convexSupport Q)).Nonempty :=
    ⟨((1:ℝ)/8,(1:ℝ)/8),interior_maximal sub op (by norm_num [U])⟩
  have cl : convexSupport Q ⊆ domain := by
    rw [← positive_depth_closure Q full]
    exact closure_minimal (fun x hx => inside (positive_mem_convexSupport uniform ((eq x) ▸ hx))) domain_closed
  filter_upwards [Q.support_mem_ae] with x hx
  exact cl (subset_closure (subset_convexHull ℝ _ hx))

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped Topology

def midpoint (u : Plane) (h : ℝ) : Plane := (h/(2*u.1),h/(2*u.2))

theorem at_midpoint (u : Plane) (ua : 0<u.1) (ub : 0<u.2) (h : ℝ) :
    linear u (midpoint u h) = h ∧ u.1*(midpoint u h).1 = u.2*(midpoint u h).2 ∧
      4*(midpoint u h).1*(midpoint u h).2 = h^2/(u.1*u.2) := by
  unfold linear midpoint
  dsimp
  constructor
  · field_simp <;> ring
  · constructor <;> field_simp <;> ring

theorem band_cdf (Q : Measure Plane) [IsProbabilityMeasure Q] (deq : ∀ p, depth Q p = depth uniform p)
    (u : Plane) (ua : 0<u.1) (ub : 0<u.2) {H : ℝ}
    (band : ∀ h, 0<h → h<H → midpoint u h ∈ sector) (t : ℝ) (ht : t<H) :
    Q.real {p | linear u p ≤ t} = if t<0 then 0 else t^2/(u.1*u.2) := by
  have full := competitor_inside Q deq
  split_ifs with neg
  · have zero : Q {p | linear u p ≤ t} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [full] with x hx
      obtain ⟨a,b,c⟩ := (mem_domain x).mp hx
      exact not_le_of_gt (neg.trans_le (show 0≤linear u x from add_nonneg (mul_nonneg ua.le a) (mul_nonneg ub.le b)))
    simp [measureReal_def,zero]
  have t0 := le_of_not_gt neg
  apply le_antisymm
  · have bound (b : ℝ) (tb : t<b) (bh : b<H) : Q.real {p | linear u p ≤ t} ≤ b^2/(u.1*u.2) := by
      obtain ⟨val,axis,form⟩ := at_midpoint u ua ub b
      rw [← form]
      exact contact_sector Q domain_compact full deq (midpoint u b) u (band b (t0.trans_lt tb) bh) ua ub axis (by rw [val]; exact tb)
    have cv : Continuous (fun b : ℝ => b^2/(u.1*u.2)) := by fun_prop
    apply le_of_tendsto_of_tendsto (b:=𝓝[>] t) tendsto_const_nhds cv.continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin (a:=t) (s:=Ioi t),(gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with b hb hH
    exact bound b hb hH
  · rcases eq_or_lt_of_le t0 with eq | pos
    · rw [←eq]; simp [measureReal_def]
    obtain ⟨val,axis,form⟩ := at_midpoint u ua ub t
    have un : u ≠ 0 := by intro e; simp [e] at ua
    have d := depth_le Q (midpoint u t) u un
    rwa [deq,sector_depth (band t pos ht),form,half,val] at d

theorem band_projection (Q : Measure Plane) [IsProbabilityMeasure Q] (deq : ∀ p, depth Q p = depth uniform p)
    (u : Plane) (ua : 0<u.1) (ub : 0<u.2) {T H : ℝ} (th : T<H)
    (band : ∀ h, 0<h → h<H → midpoint u h ∈ sector) :
    (Q.map (linear u)).restrict (Iio T) = (uniform.map (linear u)).restrict (Iio T) := by
  have lm : Measurable (linear u) := by unfold linear; fun_prop
  have eq (t : ℝ) (leT : t≤T) : (Q.map (linear u)) (Iic t) = (uniform.map (linear u)) (Iic t) := by
    rw [Measure.map_apply lm measurableSet_Iic,Measure.map_apply lm measurableSet_Iic]
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (band_cdf Q deq u ua ub band t (leT.trans_lt th)).trans
      (band_cdf uniform (fun _ => rfl) u ua ub band t (leT.trans_lt th)).symm
  have closed : (Q.map (linear u)).restrict (Iic T) = (uniform.map (linear u)).restrict (Iic T) := by
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.restrict_apply measurableSet_Iic,Measure.restrict_apply measurableSet_Iic,Iic_inter_Iic]
    exact eq (min t T) (min_le_right ..)
  have r := congrArg (fun ρ : Measure ℝ => ρ.restrict (Iio T)) closed
  simpa only [Measure.restrict_restrict measurableSet_Iio,inter_eq_left.mpr Iio_subset_Iic_self] using r

end TriangleDepthLaw
end

section
namespace TriangleDepthMoments
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology BoundedContinuousFunction
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem integral_continuous (μ : Measure X) [IsFiniteMeasure μ] : Continuous (fun f : C(X,ℝ) => ∫ x, f x ∂μ) := by
  have h := (MeasureTheory.continuous_integral (μ:=μ) (G:=ℝ)).comp (ContinuousMap.toLp 1 μ ℝ).continuous
  apply h.congr
  intro f
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ (𝕜:=ℝ) (p:=1) f)

theorem compact_plane_moments_ext [HasOuterApproxClosed X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (z w : C(X,ℝ)) (sep : ∀ x y : X, x ≠ y → z x ≠ z y ∨ w x ≠ w y)
    (mom : ∀ (j k : ℕ), ∫ x, (z x)^j*(w x)^k ∂μ = ∫ x, (z x)^j*(w x)^k ∂ν) : μ = ν := by
  let a : Fin 2 → C(X,ℝ) := ![z,w]
  let e := MvPolynomial.aeval a (R:=ℝ)
  let A := e.range
  have sw : A.SeparatesPoints := by
    intro x y ne
    rcases sep x y ne with h | h
    · exact ⟨z,⟨z,⟨MvPolynomial.X 0,by simp [e,a]⟩,rfl⟩,h⟩
    · exact ⟨w,⟨w,⟨MvPolynomial.X 1,by simp [e,a]⟩,rfl⟩,h⟩
  have tests (p : MvPolynomial (Fin 2) ℝ) : ∫ x, e p x ∂μ = ∫ x, e p x ∂ν := by
    induction p using MvPolynomial.induction_on' with
    | monomial ex r =>
      have form (x : X) : e (MvPolynomial.monomial ex r) x = r*((z x)^(ex 0)*(w x)^(ex 1)) := by
        simp [e,a,MvPolynomial.aeval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two]
      simp_rw [form]
      rw [integral_const_mul,integral_const_mul,mom]
    | add p q hp hq =>
      have int (ρ : Measure X) [IsFiniteMeasure ρ] (v : MvPolynomial (Fin 2) ℝ) : Integrable (e v) ρ :=
        (e v).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [map_add,ContinuousMap.add_apply,integral_add (int _ _) (int _ _),hp,hq]
  have closed : IsClosed {f : C(X,ℝ) | ∫ x, f x ∂μ = ∫ x, f x ∂ν} :=
    isClosed_eq (integral_continuous μ) (integral_continuous ν)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have inA := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A sw f.toContinuousMap
  have incl : (A : Set C(X,ℝ)) ⊆ {v : C(X,ℝ) | ∫ x, v x ∂μ = ∫ x, v x ∂ν} := by
    rintro v ⟨p,rfl⟩
    exact tests p
  exact closure_minimal incl closed inA

end TriangleDepthMoments
end

section
namespace TriangleDepthMoments
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology

def ramp (n : ℕ) (a : ℝ) : ℝ := (max a 0)^(n+1)

@[fun_prop] theorem continuous_ramp (n : ℕ) : Continuous (ramp n) := by unfold ramp; fun_prop

theorem ramp_derivative (n : ℕ) (a : ℝ) :
    HasDerivAt (ramp (n+1)) (((n:ℝ)+2)*ramp n a) a := by
  have plus (ha : a ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (ramp (n+1)) (((n:ℝ)+2)*ramp n a) (Ici 0) a := by
    have d := (hasDerivAt_pow (n+1+1) a).hasDerivWithinAt (s:=Ici (0:ℝ))
    apply HasDerivWithinAt.congr_of_mem (f := fun x : ℝ => x^(n+1+1)) _ (fun x hx => by simp [ramp,max_eq_left hx]) ha
    simpa [ramp,max_eq_left ha,Nat.cast_add,add_assoc] using d
  have minus (ha : a ≤ 0) :
      HasDerivWithinAt (ramp (n+1)) 0 (Iic (0:ℝ)) a := by
    apply (hasDerivWithinAt_const a (Iic (0:ℝ)) (0:ℝ)).congr_of_mem _ ha
    intro x hx; simp [ramp,max_eq_right hx]
  rcases lt_trichotomy a 0 with neg | rfl | pos
  · simpa [ramp,max_eq_right neg.le] using (minus neg.le).hasDerivAt (Iic_mem_nhds neg)
  · apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a := (0:ℝ))]
    exact (by simpa [ramp] using minus (le_refl (0:ℝ)) : HasDerivWithinAt _ _ (Iic (0:ℝ)) 0).union (plus (le_refl _))
  · exact (plus pos.le).hasDerivAt (Ici_mem_nhds pos)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def moment (μ : Measure X) (z w : C(X,ℝ)) (t h : ℝ) (k n : ℕ) : ℝ :=
  ∫ x, (w x)^k * ramp n (t-z x-h*w x) ∂μ

theorem moment_derivative (μ : Measure X) [IsFiniteMeasure μ] (z w : C(X,ℝ)) (t h : ℝ) (k n : ℕ) :
    HasDerivAt (fun b => moment μ z w t b k (n+1)) (-((n:ℝ)+2) * moment μ z w t h (k+1) n) h := by
  let F (b : ℝ) (x : X) := (w x)^k * ramp (n+1) (t-z x-b*w x)
  let G (b : ℝ) (x : X) := -((n:ℝ)+2) * ((w x)^(k+1) * ramp n (t-z x-b*w x))
  have fc (b : ℝ) : Continuous (F b) := by unfold F; fun_prop (disch := exact continuous_ramp _)
  have gc : Continuous (fun bx : ℝ × X => G bx.1 bx.2) := by
    unfold G; fun_prop (disch := exact continuous_ramp _)
  have compact : IsCompact ((Icc (h-1) (h+1) : Set ℝ) ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨B,bound⟩ := (compact.image gc).isBounded.exists_norm_le
  have der (b : ℝ) (x : X) : HasDerivAt (fun r => F r x) (G b x) b := by
    have a : HasDerivAt (fun r : ℝ => t-z x-r*w x) (-w x) b := by
      simpa only [id_eq,zero_sub,one_mul,Pi.sub_def,Pi.mul_def] using (hasDerivAt_const b (t-z x)).sub ((hasDerivAt_id b).mul_const (w x))
    have d := ((ramp_derivative n _).comp b a).const_mul ((w x)^k)
    convert d using 1 <;> dsimp [F,G,Function.comp_def] <;> ring
  have J := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F) (F':=G) (bound:=fun _ => B) (Icc_mem_nhds (by linarith : h-1<h) (by linarith : h<h+1))
    (.of_forall fun b => (fc b).aestronglyMeasurable) ((fc h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((gc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun x b hb => bound _ ⟨(b,x),⟨hb,mem_univ _⟩,rfl⟩) (integrable_const B)
    (ae_of_all _ fun x b _ => der b x)
  simpa only [F,G,moment,integral_const_mul] using J.2

end TriangleDepthMoments
end

section
namespace TriangleDepthMoments
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def projection (z w : C(X,ℝ)) (h : ℝ) (x : X) := z x + h*w x

theorem projected_ramp (μ : Measure X) (z w : C(X,ℝ)) {t T : ℝ} (ht : t ≤ T) (h : ℝ) (n : ℕ) :
    moment μ z w t h 0 n = ∫ a in Iio T, ramp n (t-a) ∂μ.map (projection z w h) := by
  have cont : Continuous (projection z w h) := by unfold projection; fun_prop
  have rc : Continuous (fun a : ℝ => ramp n (t-a)) := by fun_prop
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun a ha => by
    have : t-a ≤ 0 := by have := not_lt.mp (show ¬a<T from ha); linarith
    simp [ramp,max_eq_right this]), integral_map cont.aemeasurable rc.aestronglyMeasurable]
  simp [moment,projection,sub_add_eq_sub_sub]

theorem local_moments (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (z w : C(X,ℝ))
    {T : ℝ} (equ : ∀ᶠ h in 𝓝 (0:ℝ), (μ.map (projection z w h)).restrict (Iio T) =
      (ν.map (projection z w h)).restrict (Iio T)) (t : ℝ) (ht : t ≤ T) (k n : ℕ) :
    moment μ z w t 0 k n = moment ν z w t 0 k n := by
  have all_m (k : ℕ) : ∀ n, (fun h => moment μ z w t h k n) =ᶠ[𝓝 (0:ℝ)] fun h => moment ν z w t h k n := by
    induction k with
    | zero =>
      intro n
      filter_upwards [equ] with h a
      rw [projected_ramp μ z w ht,projected_ramp ν z w ht,a]
    | succ k ih =>
      intro n
      filter_upwards [(ih (n+1)).eventuallyEq_nhds] with b e
      have d := e.deriv_eq
      rw [(moment_derivative μ z w t b k n).deriv,(moment_derivative ν z w t b k n).deriv] at d
      exact mul_left_cancel₀ (show -((n:ℝ)+2) ≠ 0 by exact neg_ne_zero.mpr (by positivity)) d
  exact (all_m k n).self_of_nhds

def mixed (μ : Measure X) (z w : C(X,ℝ)) (t : ℝ) (l k m : ℕ) :=
  ∫ x, (z x)^l * ((w x)^k * ramp m (t-z x)) ∂μ

theorem mixed_succ (μ : Measure X) [IsFiniteMeasure μ] (z w : C(X,ℝ)) (t : ℝ) (l k m : ℕ) :
    mixed μ z w t (l+1) k m = t * mixed μ z w t l k m - mixed μ z w t l k (m+1) := by
  let f n (x : X) := (z x)^l * ((w x)^k * ramp n (t-z x))
  have cont (n : ℕ) : Continuous (f n) := by unfold f; fun_prop
  have int (n : ℕ) : Integrable (f n) μ := (cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change _ = t * (∫ x, f m x ∂μ) - ∫ x, f (m+1) x ∂μ
  rw [← integral_const_mul,← integral_sub ((int m).const_mul _) (int (m+1))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases pos : 0 ≤ t-z x
  · simp only [f,ramp,max_eq_left pos,pow_succ]; ring
  · simp [f,ramp,max_eq_right (le_of_not_ge pos)]

theorem mixed_moments (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (z w : C(X,ℝ))
    {T : ℝ} (equ : ∀ᶠ h in 𝓝 (0:ℝ), (μ.map (projection z w h)).restrict (Iio T) =
      (ν.map (projection z w h)).restrict (Iio T)) (t : ℝ) (ht : t ≤ T) (l k m : ℕ) :
    mixed μ z w t l k m = mixed ν z w t l k m := by
  induction l generalizing m with
  | zero => simpa [mixed,moment] using local_moments μ ν z w equ t ht k m
  | succ l ih => rw [mixed_succ,mixed_succ,ih,ih]

end TriangleDepthMoments
end

section
namespace TriangleDepthMoments
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [HasOuterApproxClosed X]

/-- Local one-sided projection uniqueness. The two continuous coordinates separate the points
of the compact support. Agreement of the lower-tail projection measures for every sufficiently
small tilt determines the entire measure strictly below the threshold. -/
theorem compact_local_projection (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (z w : C(X,ℝ)) (sep : ∀ x y : X, x ≠ y → z x ≠ z y ∨ w x ≠ w y) (T : ℝ)
    (equ : ∀ᶠ h in 𝓝 (0:ℝ), (μ.map (projection z w h)).restrict (Iio T) =
      (ν.map (projection z w h)).restrict (Iio T)) :
    μ.restrict {x | z x < T} = ν.restrict {x | z x < T} := by
  let f (x : X) := ramp 0 (T-z x)
  let F (x : X) := ENNReal.ofReal (f x)
  have fc : Continuous f := by unfold f; fun_prop
  have fm : Measurable F := fc.measurable.ennreal_ofReal
  have finite (ρ : Measure X) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.withDensity F) := by
    apply isFiniteMeasure_withDensity
    exact ((fc.integrable_of_hasCompactSupport (μ:=ρ) (HasCompactSupport.of_compactSpace _)).lintegral_lt_top).ne

  haveI := finite μ
  haveI := finite ν
  have eq : μ.withDensity F = ν.withDensity F := by
    apply compact_plane_moments_ext _ _ z w sep
    intro j k
    have wt (ρ : Measure X) : ∫ x, (z x)^j*(w x)^k ∂ρ.withDensity F = mixed ρ z w T j k 0 := by
      rw [integral_withDensity_eq_integral_toReal_smul fm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with x
      have nn : 0 ≤ f x := by simp [f,ramp]
      simp only [F,ENNReal.toReal_ofReal nn,smul_eq_mul,f]; ring
    rw [wt,wt]
    exact mixed_moments μ ν z w equ T le_rfl j k 0
  have cancel (ρ : Measure X) : (ρ.withDensity F).withDensity (fun x => (F x)⁻¹) = ρ.restrict {x | z x < T} := by
    rw [← withDensity_mul ρ (f:=F) (g:=fun x => (F x)⁻¹) fm (by fun_prop (disch := exact fm)),← withDensity_indicator_one (μ:=ρ) (measurableSet_lt z.continuous.measurable measurable_const)]
    congr 1
    funext x
    by_cases h : z x < T
    · rw [Set.indicator_of_mem (show x ∈ {a | z a < T} from h)]
      simpa only [Pi.mul_apply,Pi.one_apply] using ENNReal.mul_inv_cancel
        (show F x ≠ 0 by simp [F,f,ramp,h,sub_pos.mpr h]) ENNReal.ofReal_ne_top
    · have zero : F x = 0 := by simp [F,f,ramp,le_of_not_gt h]
      simp [h,zero]
  rw [← cancel μ,← cancel ν,eq]

end TriangleDepthMoments
end

section
namespace TriangleDepthLaw
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped Topology

theorem local_sector_law (Q : Measure Plane) [IsProbabilityMeasure Q] (deq : ∀ x, depth Q x = depth uniform x)
    (p : Plane) (hp : p ∈ sector) :
    ∃ O : Set Plane, IsOpen O ∧ p ∈ O ∧ Q.restrict O = uniform.restrict O := by
  let a := (2*p.1)⁻¹
  let b := (2*p.2)⁻¹
  have aa : 0<a := inv_pos.mpr (mul_pos (by norm_num) hp.1)
  have bb : 0<b := inv_pos.mpr (mul_pos (by norm_num) hp.2.1)
  have mid : midpoint (a,b) 1 = p := by ext <;> dsimp [midpoint,a,b] <;> field_simp
  let F (r : ℝ × ℝ) := midpoint (a,b+r.2) r.1
  have cf : ContinuousAt F (1,0) := by
    unfold F midpoint
    fun_prop (disch := first | positivity | simpa using bb.ne')
  have base : F (1,0)=p := by simpa [F] using mid
  obtain ⟨U,hu,V,hv,rect⟩ := mem_nhds_prod_iff.mp
    (cf.preimage_mem_nhds (base ▸ sector_open.mem_nhds hp))
  have uEv : ∀ᶠ r in 𝓝 (1:ℝ), r∈U := hu
  obtain ⟨H,hH,H1⟩ := ((uEv.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a:=(1:ℝ)) (s:=Ioi 1))).exists
  have oh : (1:ℝ)<H := H1
  let T := (1+H)/2
  have tH : T<H := by dsimp [T]; linarith
  have T1 : 1<T := by dsimp [T]; linarith
  have Vpos : ∀ᶠ h in 𝓝 (0:ℝ), 0 < b+h := (continuous_const.add continuous_id).continuousAt.eventually
    (lt_mem_nhds (by simpa using bb : 0 < b+(0:ℝ)))
  have projected : ∀ᶠ h in 𝓝 (0:ℝ), (Q.map (linear (a,b+h))).restrict (Iio T) =
      (uniform.map (linear (a,b+h))).restrict (Iio T) := by
    filter_upwards [hv,Vpos] with h vh pos
    apply band_projection Q deq (a,b+h) aa pos tH
    intro r rp rh
    have part : midpoint (a,b+h) H ∈ sector := rect (show (H,h) ∈ U ×ˢ V from ⟨hH,vh⟩)
    have frac : 0<r/H := div_pos rp (by linarith)
    have scaled := sector_scale part frac ((div_le_one (by linarith)).mpr rh.le)
    convert scaled using 1 <;> ext <;> dsimp [midpoint] <;> field_simp <;> ring
  letI : CompactSpace domain := isCompact_iff_compactSpace.mp domain_compact
  let z : C(domain,ℝ) := ⟨fun x => linear (a,b) x.val,by unfold linear; fun_prop⟩
  let w : C(domain,ℝ) := ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩
  let M (ρ : Measure Plane) := ρ.comap ((↑) : domain → Plane)
  have back (ρ : Measure Plane) (sup : ∀ᵐ x ∂ρ, x ∈ domain) : (M ρ).map ((↑) : domain → Plane) = ρ :=
    (map_comap_subtype_coe domain_closed.measurableSet ρ).trans (Measure.restrict_eq_self_of_ae_mem sup)
  have sep (x y : domain) (ne : x≠y) : z x ≠ z y ∨ w x ≠ w y := by
    by_contra! bad
    apply ne
    apply Subtype.ext
    apply Prod.ext _ bad.2
    have h := bad.1
    change a*x.val.1+b*x.val.2=a*y.val.1+b*y.val.2 at h
    rw [show x.val.2=y.val.2 from bad.2] at h
    exact mul_left_cancel₀ aa.ne' (by linarith)
  have proj (ρ : Measure Plane) (h : ℝ) (sup : ∀ᵐ x ∂ρ, x ∈ domain) :
      (M ρ).map (TriangleDepthMoments.projection z w h) = ρ.map (linear (a,b+h)) := by
    conv_rhs => rw [← back ρ sup,Measure.map_map (show Measurable (linear (a,b+h)) by unfold linear; fun_prop)
      measurable_subtype_coe]
    congr 1
    funext x
    change a*x.val.1+b*x.val.2+h*x.val.2 = a*x.val.1+(b+h)*x.val.2
    ring
  have hi : ∀ᶠ h in 𝓝 (0:ℝ), ((M Q).map (TriangleDepthMoments.projection z w h)).restrict (Iio T) =
      ((M uniform).map (TriangleDepthMoments.projection z w h)).restrict (Iio T) := by
    simpa only [fun h => proj Q h (competitor_inside Q deq), fun h => proj uniform h ae_uniform_domain] using projected
  have result := TriangleDepthMoments.compact_local_projection (M Q) (M uniform) z w sep T hi
  let O := {x | linear (a,b) x<T}
  have op : IsOpen O := isOpen_lt (by unfold linear; fun_prop) continuous_const
  have val : linear (a,b) p = 1 := by rw [←mid]; exact (at_midpoint (a,b) aa bb 1).1
  refine ⟨O,op,show linear (a,b) p<T by rwa [val],?_⟩
  rw [← back Q (competitor_inside Q deq),← back uniform ae_uniform_domain,
    Measure.restrict_map measurable_subtype_coe op.measurableSet,Measure.restrict_map measurable_subtype_coe op.measurableSet]
  exact congrArg (fun ρ : Measure domain => ρ.map ((↑) : domain → Plane)) result

end TriangleDepthLaw
end

section
namespace TriangleDepthLaw
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology

theorem chord_ae {a b c t : ℝ} (h : a≠b ∨ a≠c) : ∀ᵐ x ∂uniform, score a b c x ≠ t := by
  apply measure_eq_zero_iff_ae_notMem.mp
  rcases h with hab | hac
  · have null := no_chord_mass (a:=a) (b:=c) (c:=b) (t:=t) hab
    have m := (preserving volume_swapXY pre_domain_XY).measure_preimage (s:={x | score a c b x = t})
      ((continuous_score a c b).measurable (measurableSet_singleton t)).nullMeasurableSet
    have eq : swapXY ⁻¹' {x|score a c b x=t} = {x|score a b c x=t} := by
      ext x
      change score a c b (swapXY x)=t ↔ score a b c x=t
      rw [show score a c b (swapXY x)=score a b c x by unfold score swapXY; ring]
    rw [eq] at m
    exact m.trans null
  · exact no_chord_mass hac

theorem from_YZ (Q : Measure Plane) [IsProbabilityMeasure Q] (deq : ∀ p, depth Q p = depth uniform p)
    (p : Plane) (hp : swapYZ p ∈ sector) : locallyEqual Q p := by
  haveI : IsProbabilityMeasure (Q.map swapYZ) := (Measure.isProbabilityMeasure_map_iff yz_cont.measurable.aemeasurable).mpr inferInstance
  have pres := preserving volume_swapYZ pre_domain_YZ
  exact local_map_back yz_cont yz_invol pres
    (local_sector_law (Q.map swapYZ) (compatible_map yz_invol pres yz_depth deq) (swapYZ p) hp)

theorem uniform_ae_local (Q : Measure Plane) [IsProbabilityMeasure Q] (deq : ∀ p, depth Q p = depth uniform p) :
    ∀ᵐ p ∂uniform, locallyEqual Q p := by
  filter_upwards [ae_uniform_domain,
    chord_ae (a:=0) (b:=1) (c:=0) (t:=0) (Or.inl (by norm_num)),
    chord_ae (a:=0) (b:=0) (c:=1) (t:=0) (Or.inr (by norm_num)),
    chord_ae (a:=1) (b:=0) (c:=0) (t:=0) (Or.inr (by norm_num)),
    chord_ae (a:=1) (b:=-1) (c:=0) (t:=0) (Or.inr (by norm_num)),
    chord_ae (a:=1) (b:=0) (c:=-1) (t:=0) (Or.inl (by norm_num)),
    chord_ae (a:=0) (b:=1) (c:=-1) (t:=0) (Or.inl (by norm_num))] with p dom sx sy sz dx dy dxy
  obtain ⟨px,py,h⟩ := (mem_domain p).mp dom
  simp [score] at sx sy sz dx dy dxy
  have x : 0<p.1 := lt_of_le_of_ne px (Ne.symm sx)
  have y : 0<p.2 := lt_of_le_of_ne py (Ne.symm sy)
  have cc : 0<1-p.1-p.2 := by by_contra! h'; apply sz; linarith
  by_cases first : p.1 < 1-p.1-p.2 ∧ p.2 < 1-p.1-p.2
  · exact local_sector_law Q deq p ⟨x,y,first⟩
  by_cases bigger : p.1 < p.2
  · apply from_YZ Q deq
    change 0<p.1 ∧ 0<1-p.1-p.2 ∧ p.1<1-p.1-(1-p.1-p.2) ∧ 1-p.1-p.2<1-p.1-(1-p.1-p.2)
    refine ⟨x,cc,by linarith,?_⟩
    by_contra! b; apply first
    exact ⟨by linarith,by by_contra! e; apply dy; linarith⟩
  · haveI : IsProbabilityMeasure (Q.map swapXY) := (Measure.isProbabilityMeasure_map_iff xy_cont.measurable.aemeasurable).mpr inferInstance
    have pres := preserving volume_swapXY pre_domain_XY
    apply local_map_back xy_cont xy_invol pres
    apply from_YZ (Q.map swapXY) (compatible_map xy_invol pres xy_depth deq)
    change 0<p.2 ∧ 0<1-p.2-p.1 ∧ p.2<1-p.2-(1-p.2-p.1) ∧ 1-p.2-p.1<1-p.2-(1-p.2-p.1)
    refine ⟨y,by linarith,?_,?_⟩
    · by_contra! b; apply dxy; linarith
    · by_contra! b; apply first
      exact ⟨by by_contra! e; apply dx; linarith,by by_contra! e; apply dxy; linarith⟩

/-- The uniform probability on the standard closed triangle is identified among arbitrary
Borel probabilities on the entire plane by its halfspace depth at all queries. -/
theorem standard_triangle_identification (Q : Measure Plane) [IsProbabilityMeasure Q]
    (deq : ∀ p, depth Q p = depth uniform p) : Q = uniform := by
  let I := {O : Set Plane // IsOpen O ∧ Q.restrict O = uniform.restrict O}
  let U := ⋃ i : I, i.val
  have op : IsOpen U := isOpen_iUnion (fun i:I => i.property.1)
  have full : ∀ᵐ p ∂uniform, p ∈ U := by
    filter_upwards [uniform_ae_local Q deq] with p ⟨O,h,mem,eq⟩
    exact mem_iUnion.mpr ⟨⟨O,h,eq⟩,mem⟩
  obtain ⟨S,count,all⟩ := isOpen_iUnion_countable (fun i : I => i.val) (fun i => i.property.1)
  have r : Q.restrict U = uniform.restrict U := by
    change Q.restrict (⋃ i:I,i.val) = uniform.restrict (⋃ i:I,i.val)
    rw [←all,Measure.restrict_biUnion_congr count]
    exact fun i _ => i.property.2
  have univ := congrArg (fun ρ : Measure Plane => ρ univ) r
  have qfull : ∀ᵐ p ∂Q, p ∈ U := by
    apply (mem_ae_iff_prob_eq_one op.measurableSet).mpr
    simpa [Measure.restrict_apply,(mem_ae_iff_prob_eq_one op.measurableSet).mp full] using univ
  rwa [Measure.restrict_eq_self_of_ae_mem qfull,Measure.restrict_eq_self_of_ae_mem full] at r

end TriangleDepthLaw
end

section
namespace TriangleDepthMoments
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology

/-- Compactly supported planar measures with equal lower-tail projections for every sufficiently
small tilt agree on the full open halfplane. There is no absolute continuity assumption. -/
theorem planar_local_projection (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : Set (ℝ × ℝ)} (hk : IsCompact K) (p : ∀ᵐ x ∂μ, x ∈ K) (q : ∀ᵐ x ∂ν, x ∈ K)
    (T : ℝ) (h : ∀ᶠ b in 𝓝 (0:ℝ),
      (μ.map (fun x => x.1+b*x.2)).restrict (Iio T) = (ν.map (fun x => x.1+b*x.2)).restrict (Iio T)) :
    μ.restrict {x | x.1 < T} = ν.restrict {x | x.1 < T} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let m := μ.comap ((↑) : K → ℝ × ℝ)
  let n := ν.comap ((↑) : K → ℝ × ℝ)
  have hm : m.map ((↑) : K → ℝ × ℝ) = μ :=
    (map_comap_subtype_coe hk.measurableSet μ).trans (Measure.restrict_eq_self_of_ae_mem p)
  have hn : n.map ((↑) : K → ℝ × ℝ) = ν :=
    (map_comap_subtype_coe hk.measurableSet ν).trans (Measure.restrict_eq_self_of_ae_mem q)
  let z : C(K,ℝ) := ⟨fun x => x.val.1,continuous_fst.comp continuous_subtype_val⟩
  let w : C(K,ℝ) := ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩
  have sep : ∀ x y : K, x ≠ y → z x ≠ z y ∨ w x ≠ w y := by
    intro x y ne
    by_contra! eq
    exact ne (Subtype.ext (Prod.ext eq.1 eq.2))
  have proj (b : ℝ) (ρ : Measure K) : ρ.map (projection z w b) =
      (ρ.map ((↑) : K → ℝ × ℝ)).map (fun x => x.1+b*x.2) :=
    (Measure.map_map (show Measurable (fun x : ℝ × ℝ => x.1+b*x.2) by fun_prop) measurable_subtype_coe).symm
  have hyp : ∀ᶠ b in 𝓝 (0:ℝ), (m.map (projection z w b)).restrict (Iio T) =
      (n.map (projection z w b)).restrict (Iio T) := by simpa only [proj,hm,hn] using h
  have eq := compact_local_projection m n z w sep T hyp
  rw [← hm,← hn,Measure.restrict_map measurable_subtype_coe (measurableSet_lt measurable_fst measurable_const),
    Measure.restrict_map measurable_subtype_coe (measurableSet_lt measurable_fst measurable_const)]
  exact congrArg (fun ρ : Measure K => ρ.map ((↑) : K → ℝ × ℝ)) eq

end TriangleDepthMoments
end

section
namespace TriangleDepthLaw
open Set MeasureTheory

def functional (u : Plane) : Plane →ₗ[ℝ] ℝ :=
  u.1 • LinearMap.fst ℝ ℝ ℝ + u.2 • LinearMap.snd ℝ ℝ ℝ

theorem functional_apply (u p : Plane) : functional u p = linear u p := by simp [functional,linear]

theorem affine_lower (P : Measure Plane) (F : Plane ≃ᵃ[ℝ] Plane) (p : Plane) :
    depth P p ≤ depth (P.map F) (F p) := by
  let L (u : Plane) : Plane →ₗ[ℝ] ℝ := (functional u).comp F.linear.toLinearMap
  let v (u : Plane) : Plane := (L u (1,0),L u (0,1))
  have repr (u r : Plane) : linear (v u) r = L u r := linear_form ((L u).toContinuousLinearMap) r
  have eval (u r : Plane) : L u r = linear u (F.linear r) := functional_apply _ _
  apply depth_map_le P F v F.continuous_of_finiteDimensional.measurable
  · intro u nz zero
    have van (r : Plane) : linear u r = 0 := by
      obtain ⟨s,rfl⟩ := F.linear.surjective r
      rw [← eval,← repr,zero]
      simp [linear]
    apply nz
    have a := van (1,0)
    have b := van (0,1)
    simp [linear] at a b
    exact Prod.ext a b
  · intro u x y
    have map : F.linear (x-y) = F x - F y := F.toAffineMap.linear_apply_vsub x y
    have e : L u x-L u y = linear u (F x)-linear u (F y) := by
      rw [← map_sub,eval,map,←functional_apply,LinearMap.map_sub,functional_apply,functional_apply]
    rw [repr,repr]
    constructor <;> intro h <;> linarith

theorem affine_depth (P : Measure Plane) (F : Plane ≃ᵃ[ℝ] Plane) (p : Plane) :
    depth (P.map F) (F p) = depth P p := by
  apply le_antisymm _ (affine_lower P F p)
  have h := affine_lower (P.map F) F.symm (F p)
  simpa only [Measure.map_map F.symm.continuous_of_finiteDimensional.measurable F.continuous_of_finiteDimensional.measurable,
    show ⇑F.symm ∘ ⇑F = id from funext F.symm_apply_apply,Measure.map_id,F.symm_apply_apply] using h

/-- Every nondegenerate triangle is an invertible affine image of the standard triangle.
Its uniform probability law is uniquely characterized among all planar Borel probabilities
by its Tukey depth function. No continuity or absolute continuity is required of Q. -/
theorem triangle_identification (F : Plane ≃ᵃ[ℝ] Plane) (Q : Measure Plane) [IsProbabilityMeasure Q]
    (eq : ∀ p, depth Q p = depth (uniform.map F) p) : Q = uniform.map F := by
  haveI : IsProbabilityMeasure (Q.map F.symm) :=
    (Measure.isProbabilityMeasure_map_iff F.symm.continuous_of_finiteDimensional.measurable.aemeasurable).mpr inferInstance
  have deq (p : Plane) : depth (Q.map F.symm) p = depth uniform p := by
    have h := affine_depth Q F.symm (F p)
    rwa [F.symm_apply_apply,eq,affine_depth] at h
  have result := congrArg (fun ρ : Measure Plane => ρ.map F) (standard_triangle_identification _ deq)
  simpa only [Measure.map_map F.continuous_of_finiteDimensional.measurable F.symm.continuous_of_finiteDimensional.measurable,
    show ⇑F ∘ ⇑F.symm = id from funext F.apply_symm_apply,Measure.map_id] using result

end TriangleDepthLaw
end
