module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
noncomputable section

section
namespace IsotropicRadius
open Real Set MeasureTheory Finset
abbrev radius : ℝ := √3
def coordDensity := (Set.Icc (-radius) radius).indicator (fun _ : ℝ => (2*radius)⁻¹)
def cube (d : ℕ) := {x : Fin d→ℝ | ∀ i, x i∈Set.Icc (-radius) radius}
def density (d : ℕ) := (cube d).indicator (fun _ : Fin d→ℝ => ((2*radius)⁻¹)^d)
def euclideanNorm {d : ℕ} (x : Fin d→ℝ) := √(∑ i,(x i)^2)
def logConcave {d : ℕ} (f : (Fin d→ℝ)→ℝ) := ∀ (x y : Fin d→ℝ) (a b : ℝ), 0<a→0<b→a+b=1→
    (f x)^a*(f y)^b≤f (a • x+b • y)

theorem coord_moment (k : ℕ) :
    (∫ x : ℝ, x^k*coordDensity x)= (radius^(k+1)-(-radius)^(k+1))/(k+1)*(2*radius)⁻¹ := by
  have eq (x:ℝ) : x^k*coordDensity x=(Set.Icc (-radius) radius).indicator (fun y=>y^k*(2*radius)⁻¹) x := by
    by_cases hx : x∈Set.Icc (-radius) radius <;> simp [coordDensity,hx]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (show -radius≤radius by linarith [Real.sqrt_nonneg 3]),
    intervalIntegral.integral_mul_const,integral_pow]

theorem coord_moments : (∫ x,coordDensity x)=1 ∧ (∫ x : ℝ,x*coordDensity x)=0 ∧ (∫ x : ℝ,x^2*coordDensity x)=1 := by
  have R : 0<radius := by dsimp [radius];positivity
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  change radius^2=3 at s
  have a:=coord_moment 0
  have b:=coord_moment 1
  have c:=coord_moment 2
  norm_num at a b c
  constructor
  · rw [a];field_simp [R.ne'];ring
  constructor
  · exact b
  · rw [c];field_simp [R.ne'];nlinarith only [s]

theorem product_density {d : ℕ} (x : Fin d→ℝ) : density d x=∏ i,coordDensity (x i) := by
  classical
  by_cases hx : x∈cube d
  · rw [density,Set.indicator_of_mem hx]
    simp only [coordDensity,Set.indicator_of_mem (hx _)]
    simp
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp hx
    rw [density,Set.indicator_of_notMem hx,Finset.prod_eq_zero (Finset.mem_univ j) (by simp [coordDensity,hj])]
    
theorem cube_moment {d : ℕ} (k : Fin d→ℕ) :
    (∫ x : Fin d→ℝ, (∏ i, (x i)^(k i))*density d x)=∏ i,∫ x : ℝ,x^(k i)*coordDensity x := by
  simp_rw [product_density,←Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i x=>x^(k i)*coordDensity x)

/-- Polynomial moments are absolutely integrable for every multi-index. -/
theorem integrable_moments {d : ℕ} (k : Fin d→ℕ) :
    Integrable (fun x : Fin d→ℝ=>(∏ i,(x i)^(k i))*density d x) := by
  have scalar (n : ℕ) : Integrable (fun x : ℝ=>x^n*coordDensity x) := by
    have eq : (fun x : ℝ=>x^n*coordDensity x)=(Set.Icc (-radius) radius).indicator (fun x=>x^n*(2*radius)⁻¹) := by
      funext x;by_cases hx:x∈Set.Icc (-radius) radius <;> simp [coordDensity,hx]
    rw [eq,integrable_indicator_iff measurableSet_Icc]
    exact (show Continuous (fun x : ℝ=>x^n*(2*radius)⁻¹) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [product_density,←Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i=>scalar (k i))

theorem cube_mass (d : ℕ) : (∫ x,density d x)=1 := by
  simpa [coord_moments.1] using (cube_moment (d:=d) fun _=>0)

theorem cube_mean {d : ℕ} (i : Fin d) : (∫ x : Fin d→ℝ, x i*density d x)=0 := by
  classical
  have eq (x : Fin d→ℝ) : (∏ j,(x j)^(if i=j then 1 else 0))=x i := by simp
  have h:=cube_moment (d:=d) (fun j=>if i=j then 1 else 0)
  simp_rw [eq] at h
  rw [h,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coord_moments.2.1])]

theorem cube_covariance {d : ℕ} (i j : Fin d) :
    (∫ x : Fin d→ℝ,x i*x j*density d x)=if i=j then 1 else 0 := by
  classical
  let k:=fun l : Fin d=>(if i=l then 1 else 0)+(if j=l then 1 else 0)
  have eq (x : Fin d→ℝ) : (∏ l, (x l)^(k l))=x i*x j := by
    simp only [k,pow_add,Finset.prod_mul_distrib];simp
  have h:=cube_moment k
  simp_rw [eq] at h
  rw [h]
  by_cases hij : i=j
  · subst j
    simp only [if_true]
    apply Finset.prod_eq_one
    intro l _
    by_cases hl:i=l <;> simp [k,hl,coord_moments.1,coord_moments.2.2]
  · rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [k,Ne.symm hij,coord_moments.2.1])

theorem cube_closed (d : ℕ) : IsClosed (cube d) := by
  change IsClosed {x : Fin d→ℝ | ∀ i,x i∈Set.Icc (-radius) radius}
  rw [show {x : Fin d→ℝ | ∀ i,x i∈Set.Icc (-radius) radius}=(⋂ i,(fun x : Fin d→ℝ=>x i) ⁻¹' Set.Icc (-radius) radius) by ext x;simp]
  exact isClosed_iInter (f:=fun i=>(fun x : Fin d→ℝ=>x i) ⁻¹' Set.Icc (-radius) radius)
    (fun i=>isClosed_Icc.preimage (continuous_apply i))

theorem cube_convex (d : ℕ) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_Icc (-radius) radius) (hx i) (hy i) ha hb hab

theorem cube_regular (d : ℕ) : UpperSemicontinuous (density d) ∧ Measurable (density d) ∧
    (∀ x,0≤density d x) ∧ (∀ x,density d (-x)=density d x) ∧ logConcave (density d) := by
  have C : 0<((2*radius)⁻¹)^d := by dsimp [radius];positivity
  refine ⟨(cube_closed d).upperSemicontinuous_indicator C.le,measurable_const.indicator (cube_closed d).measurableSet,?_,?_,?_⟩
  · intro x;by_cases hx : x∈cube d <;> simp [density,hx,C.le]
  · have sym (x:Fin d→ℝ) (hx : x∈cube d) : -x∈cube d := by intro i;exact ⟨by simpa using neg_le_neg (hx i).2,by simpa using neg_le_neg (hx i).1⟩
    intro x
    by_cases hx : x∈cube d
    · simp [density,hx,sym x hx]
    · have hn : -x∉cube d := fun h=>hx (by simpa using sym (-x) h)
      simp [density,hx,hn]
  · intro x y a b ha hb hab
    have nn : 0≤density d (a • x+b • y) := by apply Set.indicator_nonneg;exact fun _ _=>C.le
    by_cases hx : x∈cube d
    · by_cases hy : y∈cube d
      · have hxy := cube_convex d hx hy ha.le hb.le hab
        simp only [density,Set.indicator_of_mem hx,Set.indicator_of_mem hy,Set.indicator_of_mem hxy,←Real.rpow_add C,hab,Real.rpow_one,le_refl]
      · simpa [density,hy,Real.zero_rpow hb.ne'] using nn
    · simpa [density,hx,Real.zero_rpow ha.ne'] using nn

/-- In every positive dimension the even, upper semicontinuous log-concave unit-covariance
probability density of the cube vanishes at a point of any prescribed radius above √3. -/
theorem sharpness (d : ℕ) (i : Fin d) (R : ℝ) (hR : radius<R) :
    UpperSemicontinuous (density d) ∧ Measurable (density d) ∧ (∀ x,0≤density d x) ∧
    (∀ x,density d (-x)=density d x) ∧ logConcave (density d) ∧
    (∫ x,density d x)=1 ∧ (∀ j, (∫ x : Fin d→ℝ,x j*density d x)=0) ∧
    (∀ j k, (∫ x : Fin d→ℝ,x j*x k*density d x)=if j=k then 1 else 0) ∧
    0<density d 0 ∧ ∃ x : Fin d→ℝ, euclideanNorm x=R ∧ density d x=0 := by
  obtain ⟨u,m,n,s,c⟩:=cube_regular d
  refine ⟨u,m,n,s,c,cube_mass d,cube_mean,cube_covariance,?_,?_⟩
  · have h0 : (0:Fin d→ℝ)∈cube d := fun j=>⟨by simp [radius],by simp [radius]⟩
    simp [density,h0,radius]
  · let x:=fun j : Fin d=>if i=j then R else 0
    refine ⟨x,?_,?_⟩
    · simp [euclideanNorm,x,Real.sqrt_sq (show 0≤R by linarith [Real.sqrt_nonneg 3])]
    · exact Set.indicator_of_notMem (fun h=> (not_le.mpr hR) (by simpa [x] using (h i).2)) _

/-- Coordinate sections of the product cube, parametrized by the translated d-plane coordinate. -/
def cubeSection (d k : ℕ) (x : Fin d→ℝ) := {z : Fin k→ℝ | (x,z)∈cube d ×ˢ cube k}

theorem cube_volume (d : ℕ) : volume (cube d)=ENNReal.ofReal (2*radius)^d := by
  have eq : cube d=Set.univ.pi (fun _ : Fin d=>Set.Icc (-radius) radius) := by
    ext x;simp only [cube,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies]
  rw [eq,volume_pi_pi]
  simp [Real.volume_Icc,two_mul,sub_neg_eq_add]

theorem section_sharpness (d k : ℕ) (i : Fin d) (R : ℝ) (hR : radius<R) :
    volume (cubeSection d k 0)=ENNReal.ofReal (2*radius)^k ∧
    ∃ x : Fin d→ℝ, euclideanNorm x=R ∧ cubeSection d k x=∅ ∧ volume (cubeSection d k x)=0 := by
  have h0 : (0:Fin d→ℝ)∈cube d := fun j=>⟨by simp [radius],by simp [radius]⟩
  have cs : cubeSection d k 0=cube k := by ext z;simp [cubeSection,h0]
  refine ⟨cs ▸ cube_volume k,?_⟩
  obtain ⟨x,hr,hx⟩:=(sharpness d i R hR).2.2.2.2.2.2.2.2.2
  have outside : x∉cube d := by
    intro h
    rw [density,Set.indicator_of_mem h] at hx
    exact (ne_of_gt (by dsimp [radius];positivity : 0<((2*radius)⁻¹)^d)) hx
  have cs' : cubeSection d k x=∅ := by ext z;simp [cubeSection,outside]
  exact ⟨x,hr,cs',by simp [cs']⟩

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Function Real
variable {d : ℕ}
abbrev Coords (d : ℕ) := Fin d→ℝ
def fiber (i : Fin d) (K : Set (Coords d)) (x : Coords d) := {s : ℝ | update x i s∈K}
def steiner (i : Fin d) (K : Set (Coords d)) := {x : Coords d | ∃ a∈fiber i K x, ∃ b∈fiber i K x, x i=(a-b)/2}

theorem coord_update_combo (i : Fin d) (x y : Coords d) (u v a b : ℝ) :
    update (u • x+v • y) i (u*a+v*b) = u • update x i a+v • update y i b := by
  ext j;by_cases h:j=i <;> simp [h,Pi.smul_apply,smul_eq_mul,Function.update_of_ne]

theorem steiner_convex {i : Fin d} {K : Set (Coords d)} (hc : Convex ℝ K) : Convex ℝ (steiner i K) := by
  rintro x ⟨a,ha,b,hb,hi⟩ y ⟨c,hc',e,he,hj⟩ u v hu hv huv
  refine ⟨u*a+v*c,?_,u*b+v*e,?_,?_⟩
  · change update _ _ _∈K
    rw [coord_update_combo];exact hc ha hc' hu hv huv
  · change update _ _ _∈K
    rw [coord_update_combo];exact hc hb he hu hv huv
  · change u*x i+v*y i=_
    rw [hi,hj];ring

def agreeExcept (i : Fin d) (x y : Coords d) := ∀ j, j≠i→x j=y j

theorem agree_closed (i : Fin d) : IsClosed {p : Coords d×Coords d | agreeExcept i p.1 p.2} := by
  change IsClosed {p : Coords d×Coords d | ∀ j, j≠i→p.1 j=p.2 j}
  rw [show {p : Coords d×Coords d | ∀ j,j≠i→p.1 j=p.2 j}=⋂ j,{p : Coords d×Coords d | j≠i→p.1 j=p.2 j} by ext x;simp]
  apply isClosed_iInter;intro j
  by_cases h:j=i
  · simp [h]
  · simpa [h] using isClosed_eq ((continuous_apply j).comp continuous_fst) ((continuous_apply j).comp continuous_snd)

theorem steiner_compact {i : Fin d} {K : Set (Coords d)} (hk : IsCompact K) : IsCompact (steiner i K) := by
  let L:=(K ×ˢ K) ∩ {p : Coords d×Coords d | agreeExcept i p.1 p.2}
  let mid:= fun p : Coords d×Coords d=>update p.1 i ((p.1 i-p.2 i)/2)
  have heq : steiner i K=mid '' L := by
    ext x
    constructor
    · rintro ⟨a,ha,b,hb,hi⟩
      refine ⟨(update x i a,update x i b),⟨⟨ha,hb⟩,?_⟩,?_⟩
      · intro j hj;simp [hj,update_of_ne]
      · ext j;by_cases h:j=i
        · subst j;simp [mid,hi]
        · simp [mid,update_of_ne h]
    · rintro ⟨⟨p,q⟩,⟨⟨hp,hq⟩,agreement⟩,rfl⟩
      refine ⟨p i,?_,q i,?_,?_⟩
      · simpa [fiber,mid] using hp
      · change update (update p i ((p i-q i)/2)) i (q i)∈K
        rw [update_idem]
        convert hq using 1
        ext j;by_cases h:j=i
        · simp [h]
        · exact (update_of_ne h ..).trans (agreement j h)
      · simp [mid]
  rw [heq]
  apply ((hk.prod hk).inter_right (agree_closed i)).image
  apply continuous_pi;intro j
  by_cases hj:j=i
  · subst j;simp [mid];fun_prop
  · simp [mid,update_of_ne hj];fun_prop

theorem fiber_compact {i : Fin d} {K : Set (Coords d)} (hk : IsCompact K) (x : Coords d) :
    IsCompact (fiber i K x) := by
  let slice:=K ∩ {z : Coords d | agreeExcept i z x}
  have closed : IsClosed {z : Coords d | agreeExcept i z x} :=
    (agree_closed i).preimage (continuous_id.prodMk continuous_const)
  have eq : fiber i K x=(fun z : Coords d=>z i) '' slice := by
    ext s;constructor
    · intro hs
      exact ⟨update x i s,⟨hs,fun j hj=>update_of_ne hj ..⟩,update_self ..⟩
    · rintro ⟨z,⟨hz,eq⟩,rfl⟩
      change update x i (z i)∈K
      convert hz using 1
      ext j;by_cases h:j=i
      · simp [h]
      · simp [update_of_ne h,eq j h]
  rw [eq];exact (hk.inter_right closed).image (continuous_apply i)

theorem fiber_convex {i : Fin d} {K : Set (Coords d)} (hc : Convex ℝ K) (x : Coords d) :
    Convex ℝ (fiber i K x) := by
  intro a ha b hb u v hu hv huv
  have sum : u • x+v • x=x := by rw [←add_smul,huv,one_smul]
  change update x i (u*a+v*b)∈K
  rw [←sum,coord_update_combo]
  exact hc ha hb hu hv huv

theorem fiber_steiner (i : Fin d) (K : Set (Coords d)) (x : Coords d) :
    fiber i (steiner i K) x = {s | ∃ a∈fiber i K x, ∃ b∈fiber i K x, s=(a-b)/2} := by
  ext s;simp [fiber,steiner]

theorem centered_interval (a b : ℝ) (hab : a≤b) :
    {s : ℝ | ∃ x∈Icc a b, ∃ y∈Icc a b, s=(x-y)/2}=Icc (-(b-a)/2) ((b-a)/2) := by
  ext s;constructor
  · rintro ⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,rfl⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hs,hs'⟩
    by_cases pos : 0≤s
    · exact ⟨a+2*s,⟨by linarith,by linarith⟩,a,⟨le_rfl,hab⟩,by ring⟩
    · exact ⟨a,⟨le_rfl,hab⟩,a-2*s,⟨by linarith,by linarith⟩,by ring⟩

theorem fiber_volume {K : Set (Coords d)} (compact : IsCompact K) (conv : Convex ℝ K) (i : Fin d) (x : Coords d) :
    volume (fiber i (steiner i K) x)=volume (fiber i K x) := by
  rw [fiber_steiner]
  rcases (fiber i K x).eq_empty_or_nonempty with hempty|hne
  · simp [hempty]
  · have hI:=eq_Icc_of_connected_compact ⟨hne,(fiber_convex conv x).isPreconnected⟩ (fiber_compact compact x)
    have order:=csInf_le_csSup hne (fiber_compact compact x).bddBelow (fiber_compact compact x).bddAbove
    rw [hI,centered_interval _ _ order,Real.volume_Icc,Real.volume_Icc]
    congr 1;ring

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Function Real

variable {n : ℕ}
abbrev insertCoord (i : Fin (n+1)) (s : ℝ) (x : Coords n) : Coords (n+1) := i.insertNth s x

theorem slice_integral {K : Set (Coords (n+1))} (compact : IsCompact K) (i : Fin (n+1))
    {g : Coords (n+1)→ℝ} (cont : Continuous g) :
    (∫ x in K,g x)=∫ y : Coords n,∫ s in fiber i K (insertCoord i 0 y), g (insertCoord i s y) := by
  let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i
  have hp:=(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>volume (α:=ℝ)) i).symm
  have hK := compact.isClosed.measurableSet
  have ht : Integrable (K.indicator g) := (integrable_indicator_iff hK).mpr (cont.continuousOn.integrableOn_compact compact)
  rw [←integral_indicator hK]
  change (∫ x,K.indicator g x ∂Measure.pi fun _=>volume)=_
  rw [←hp.integral_comp']
  let h := fun z : ℝ×Coords n=>K.indicator g (E.symm z)
  have hi : Integrable h (volume.prod volume) := (hp.integrable_comp_emb E.symm.measurableEmbedding).mpr ht
  change (∫ z,h z ∂volume.prod volume)=_
  rw [integral_prod_symm h hi]
  apply integral_congr_ae;filter_upwards with y
  rw [←integral_indicator (fiber_compact compact _).isClosed.measurableSet]
  apply integral_congr_ae;filter_upwards with s
  change K.indicator g (insertCoord i s y)=_
  by_cases hs:insertCoord i s y∈K
  · have hf:s∈fiber i K (insertCoord i 0 y) := by simpa only [fiber,Set.mem_setOf_eq,insertCoord,Fin.update_insertNth] using hs
    simp [hs,hf]
  · have hf:s∉fiber i K (insertCoord i 0 y) := by simpa only [fiber,Set.mem_setOf_eq,insertCoord,Fin.update_insertNth] using hs
    simp [hs,hf]

theorem slice_const_coord {K : Set (Coords (n+1))} (compact : IsCompact K) {i j : Fin (n+1)} (hne : j≠i)
    {g : ℝ→ℝ} (cont : Continuous g) :
    (∫ x in K,g (x j))=∫ y : Coords n, (volume.real (fiber i K (insertCoord i 0 y)))*g ((insertCoord i 0 y) j) := by
  rw [slice_integral compact i (g:=fun x=>g (x j)) (cont.comp (continuous_apply j))]
  apply integral_congr_ae;filter_upwards with y
  have same (s : ℝ) : insertCoord i s y j=insertCoord i 0 y j := by
    rw [show insertCoord i s y=update (insertCoord i 0 y) i s by exact (Fin.update_insertNth ..).symm,update_of_ne hne]
  simp_rw [same]
  simp [Measure.real,smul_eq_mul]

theorem steiner_integral_coord {K : Set (Coords (n+1))} (compact : IsCompact K) (conv : Convex ℝ K) {i j : Fin (n+1)}
    (hne : j≠i) {g : ℝ→ℝ} (cont : Continuous g) :
    (∫ x in steiner i K,g (x j))=∫ x in K,g (x j) := by
  rw [slice_const_coord (steiner_compact compact) hne cont,slice_const_coord compact hne cont]
  simp only [Measure.real,fiber_volume compact conv]

theorem centered_moment {a h : ℝ} (ha : 0≤a) (hh : a≤h) :
    (∫ s in Icc (-a) a,s^2) ≤ h^2/3 * volume.real (Icc (-a) a) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith),integral_pow]
  simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤a+a)]
  nlinarith only [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hh) ha]

theorem directional_fiber {K : Set (Coords (n+1))} (compact : IsCompact K) (conv : Convex ℝ K)
    (i : Fin (n+1)) (sym : ∀ x∈K,update x i (-x i)∈K) {h : ℝ} (bound : ∀ x∈K, |x i|≤h) (y : Coords n) :
    (∫ s in fiber i K (insertCoord i 0 y), s^2)≤h^2/3*volume.real (fiber i K (insertCoord i 0 y)) := by
  let F:=fiber i K (insertCoord i 0 y)
  rcases F.eq_empty_or_nonempty with empty|ne
  · change (∫ s in F,s^2)≤h^2/3*volume.real F
    simp [empty]
  · have fI : F=Icc (sInf F) (sSup F) := eq_Icc_of_connected_compact ⟨ne,(fiber_convex conv _).isPreconnected⟩ (fiber_compact compact _)
    have finf : sInf F∈F := (fiber_compact compact _).sInf_mem ne
    have fsup : sSup F∈F := (fiber_compact compact _).sSup_mem ne
    have negClosed (s : ℝ) (hs : s∈F) : -s∈F := by
      have v:=sym (update (insertCoord i 0 y) i s) hs
      change update (insertCoord i 0 y) i (-s)∈K
      simpa only [update_self,update_idem] using v
    have a:=negClosed _ finf
    have b:=negClosed _ fsup
    have ha:=(Set.ext_iff.mp fI _).mp a
    have hb:=(Set.ext_iff.mp fI _).mp b
    have hi:=(Set.ext_iff.mp fI _).mp finf
    have ends : sInf F= -sSup F := by linarith [ha.2,hb.1]
    have pos : 0≤sSup F := by linarith [hi.2]
    have inK : update (insertCoord i 0 y) i (sSup F)∈K := (fiber_compact compact _).sSup_mem ne
    have hb:=bound _ inK
    simp only [update_self,abs_of_nonneg pos] at hb
    change (∫ s in F,s^2)≤h^2/3*volume.real F
    rw [fI,ends]
    exact centered_moment pos hb

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Function Real
variable {n : ℕ}
def partialReflection (J : Finset (Fin (n+1))) (x : Coords (n+1)) : Coords (n+1) :=
  fun j=>if j∈J then x j else -x j

theorem steiner_diagonal {i : Fin (n+1)} {K : Set (Coords (n+1))} (c : Coords (n+1))
    (sym : ∀ x∈K,(fun j=>c j*x j)∈K) :
    ∀ x∈steiner i K,(fun j=>c j*x j)∈steiner i K := by
  rintro x ⟨a,ha,b,hb,hi⟩
  have eq (s : ℝ) : update (fun j=>c j*x j) i (c i*s)=(fun j=>c j*update x i s j) := by
    ext j;by_cases h:j=i <;> simp [h,update_of_ne]
  refine ⟨c i*a,?_,c i*b,?_,?_⟩
  · change update _ _ _∈K;rw [eq];exact sym _ ha
  · change update _ _ _∈K;rw [eq];exact sym _ hb
  · change c i*x i=_
    rw [hi];ring

theorem steiner_mirror {i : Fin (n+1)} {K : Set (Coords (n+1))} :
    ∀ x∈steiner i K,update x i (-x i)∈steiner i K := by
  rintro x ⟨a,ha,b,hb,hi⟩
  refine ⟨b,?_,a,?_,?_⟩
  · simpa only [fiber,Set.mem_setOf_eq,update_idem] using hb
  · simpa only [fiber,Set.mem_setOf_eq,update_idem] using ha
  · rw [update_self,hi];ring

theorem preserved_reflection {i : Fin (n+1)} {K : Set (Coords (n+1))} {J : Finset (Fin (n+1))}
    (sym : ∀ x∈K,partialReflection J x∈K) : ∀ x∈steiner i K,partialReflection J x∈steiner i K := by
  let c : Coords (n+1) := fun j=>if j∈J then 1 else -1
  have eq (x : Coords (n+1)) : (fun j=>c j*x j)=partialReflection J x := by
    ext j;by_cases h:j∈J <;> simp [partialReflection,c,h]
  simpa only [eq] using steiner_diagonal (i:=i) (K:=K) c (fun x hx=> (eq x).symm ▸ sym x hx)

theorem complete_axes {K : Set (Coords (n+1))} (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ x∈K,-x∈K)
    (j : Fin (n+1)) {h : ℝ} (bound : ∀ x∈K, |x j|≤h) (J : Finset (Fin (n+1))) (hj : j∉J) :
    ∃ L : Set (Coords (n+1)), IsCompact L ∧ Convex ℝ L ∧ (∀ x∈L,partialReflection J x∈L) ∧
      (∀ x∈L, |x j|≤h) ∧ ∀ (f : ℝ→ℝ), Continuous f → (∫ x in L,f (x j))=∫ x in K,f (x j) := by
  classical
  induction J using Finset.induction with
  | empty =>
    refine ⟨K,ck,cv,?_,bound,fun _ _ => rfl⟩
    intro x hx
    rw [show partialReflection ∅ x= -x by ext k;simp [partialReflection]]
    exact sym _ hx
  | insert i J hi ih =>
    have ji : j≠i := fun e=>hj (Finset.mem_insert.mpr (Or.inl e))
    obtain ⟨L,hL,cL,sL,bL,gL⟩:=ih (fun hm=>hj (Finset.mem_insert_of_mem hm))
    refine ⟨steiner i L,steiner_compact hL,steiner_convex cL,?_,?_,?_⟩
    · intro x hx
      have hs:=preserved_reflection (i:=i) sL x hx
      have newSym:=steiner_mirror _ hs
      convert newSym using 1
      ext k;by_cases hki:k=i
      · subst k;simp [partialReflection,hi]
      · simp [partialReflection,Finset.mem_insert,update_of_ne hki,hki]
    · rintro x ⟨a,ha,b,hb,_⟩
      simpa [update_of_ne ji] using bL _ ha
    · intro f hf
      exact (steiner_integral_coord hL cL ji hf).trans (gL f hf)

theorem coordinate_moment {K : Set (Coords (n+1))} (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ x∈K,-x∈K)
    (j : Fin (n+1)) {h : ℝ} (bound : ∀ x∈K, |x j|≤h) :
    (∫ x in K,(x j)^2)≤h^2/3 * volume.real K := by
  classical
  obtain ⟨L,hL,cL,sL,bL,gL⟩:=complete_axes ck cv sym j bound (Finset.univ.erase j) (by simp)
  have reflection (x) : partialReflection (Finset.univ.erase j) x=update x j (-x j) := by
    ext k;by_cases hkj : k=j <;> simp [partialReflection,hkj,update_of_ne]
  have mirror : ∀ x∈L,update x j (-x j)∈L := fun x hx=> (reflection x) ▸ sL x hx
  have volumeEq:=gL (fun _ => 1) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at volumeEq
  rw [←gL (fun s=>s^2) (continuous_id.pow 2),←volumeEq]
  rw [slice_integral hL j (g:=fun x=>(x j)^2) ((continuous_apply j).pow 2)]
  simp only [insertCoord,Fin.insertNth_apply_same]
  let F:=fun y : Coords n=>fiber j L (insertCoord j 0 y)
  have measL:=hL.isClosed.measurableSet
  let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) j
  have hp:=(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>volume (α:=ℝ)) j).symm
  have hreal (y : Coords n) : volume.real (F y)=∫ s : ℝ,L.indicator (fun _=> (1:ℝ)) (E.symm (s,y)) := by
    rw [show volume.real (F y)=(∫ _ in F y,(1:ℝ)) by simp]
    · rw [←integral_indicator (fiber_compact hL _).isClosed.measurableSet]
      apply integral_congr_ae;filter_upwards with s
      change (F y).indicator _ s=L.indicator _ (insertCoord j s y)
      have mem : s∈F y ↔ insertCoord j s y∈L := by simp [F,fiber,insertCoord,Fin.update_insertNth]
      by_cases hx:s∈F y
      · simp [hx,mem.mp hx]
      · have hy : insertCoord j s y∉L := fun h=>hx (mem.mpr h)
        rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hy]
  have sliceInt (g : Coords (n+1)→ℝ) (cont : Continuous g) :
      Integrable (fun y : Coords n=>∫ s : ℝ,L.indicator g (E.symm (s,y))) := by
    have hG : Integrable (L.indicator g) := (integrable_indicator_iff measL).mpr (cont.continuousOn.integrableOn_compact hL)
    exact ((hp.integrable_comp_emb E.symm.measurableEmbedding).mpr hG).integral_prod_right
  have volInt : Integrable (fun y=>volume.real (F y)) := by simp_rw [hreal];exact sliceInt _ continuous_const
  have mass:=slice_integral hL j (g:=fun _=> (1:ℝ)) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at mass
  rw [mass,←integral_const_mul]
  change (∫ y : Coords n,∫ s in F y,s^2)≤∫ y : Coords n,h^2/3*volume.real (F y)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>integral_nonneg (fun _=>sq_nonneg _))) (volInt.const_mul _)
  exact Filter.Eventually.of_forall (directional_fiber hL cL j mirror bL)

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Function Real
open scoped RealInnerProductSpace
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem directional_moment {n : ℕ} {K : Set (Space (n+1))} (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ x∈K,-x∈K)
    {u : Space (n+1)} (unit : ‖u‖=1) {h : ℝ} (bound : ∀ x∈K, |⟪u,x⟫|≤h) :
    (∫ x in K,⟪u,x⟫^2)≤h^2/3 * volume.real K := by
  let j : Fin (n+1):=0
  let e : Space (n+1):=EuclideanSpace.single j (1:ℝ)
  let R:=(ℝ ∙ (u-e))ᗮ.reflection
  have act:R u=e := Submodule.reflection_sub (by simpa [e,unit] using unit)
  let T : Space (n+1) ≃L[ℝ] Coords (n+1) := R.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ _)
  have pres : MeasurePreserving T volume volume := (PiLp.volume_preserving_ofLp _).comp R.measurePreserving
  have apply_j (x : Space (n+1)) : (T x) j=⟪u,x⟫ := by
    rw [←R.inner_map_map,act]
    simp [T,e,EuclideanSpace.inner_single_left]
  have cp : IsCompact (T '' K) := ck.image T.continuous
  have co : Convex ℝ (T '' K) := cv.linear_image T.toLinearMap
  have sy : ∀ y∈T '' K,-y∈T '' K := by rintro _ ⟨x,hx,rfl⟩;exact ⟨-x,sym x hx,map_neg ..⟩
  have hb : ∀ y∈T '' K,|y j|≤h := by rintro _ ⟨x,hx,rfl⟩;rw [apply_j];exact bound _ hx
  have g:=coordinate_moment cp co sy j hb
  rw [pres.setIntegral_image_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y=>(y j)^2) K] at g
  have veq:=pres.setIntegral_image_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun _=>(1:ℝ)) K
  simp only [setIntegral_const,smul_eq_mul,mul_one] at veq
  simpa only [apply_j,veq] using g

structure IsotropicDensity (d : ℕ) (f : Space d→ℝ) : Prop where
  nonneg : ∀ x,0≤f x
  measurable : Measurable f
  usc : UpperSemicontinuous f
  even : ∀ x,f (-x)=f x
  logConcave : ∀ x y, ∀ a b : ℝ, 0<a→0<b→a+b=1→(f x)^a*(f y)^b≤f (a • x+b • y)
  integrable : Integrable f
  mass : (∫ x,f x)=1
  integrableSecond : ∀ u : Space d,Integrable (fun x=>⟪u,x⟫^2 * f x)
  isotropic : ∀ u : Space d,(∫ x,⟪u,x⟫^2 * f x)=‖u‖^2

theorem IsotropicDensity.mode {d : ℕ} {f : Space d→ℝ} (hf : IsotropicDensity d f) (x : Space d) : f x≤f 0 := by
  have h:=hf.logConcave x (-x) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [hf.even,smul_neg,add_neg_cancel] at h
  rcases (hf.nonneg x).eq_or_lt with hx|hx
  · rw [←hx];exact hf.nonneg 0
  · rwa [←Real.rpow_add hx,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one] at h

theorem IsotropicDensity.mode_pos {d : ℕ} {f : Space d→ℝ} (hf : IsotropicDensity d f) : 0<f 0 := by
  by_contra! h
  have zero : f=(fun _=>0) := funext fun x=>(le_trans (hf.mode x) h).antisymm (hf.nonneg x)
  have mass:=hf.mass;rw [zero] at mass;simp at mass

end IsotropicRadius
end

section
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
end

section
namespace IsotropicRadius
open Set MeasureTheory Real Metric
open scoped RealInnerProductSpace Pointwise
variable {d : ℕ} {f : Space d→ℝ}

def K (f : Space d→ℝ) (R s : ℝ) := closedBall 0 R ∩ f ⁻¹' Ici (f 0*exp (-s))
def layerVol (f : Space d→ℝ) (R s : ℝ) := volume.real (K f R s)
def width (f : Space d→ℝ) (R : ℝ) (u : Space d) (s : ℝ) := sSup ((fun x=>⟪u,x⟫) '' K f R s)

theorem level_compact (hf : IsotropicDensity d f) (R s : ℝ) : IsCompact (K f R s) :=
  (isCompact_closedBall ..).inter_right (hf.usc.isClosed_preimage _)

theorem center_level (hf : IsotropicDensity d f) {R s : ℝ} (hR : 0≤R) (hs : 0≤s) : 0∈K f R s := by
  refine ⟨by simpa using hR,?_⟩
  change f 0*exp (-s)≤f 0
  simpa using mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith : -s≤0)) (hf.nonneg 0)

theorem level_subset (hf : IsotropicDensity d f) (R : ℝ) {s t : ℝ} (hst : s≤t) : K f R s⊆K f R t := by
  intro x hx;exact ⟨hx.1,(mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hst)) (hf.nonneg 0)).trans hx.2⟩

theorem level_combo (hf : IsotropicDensity d f) {R s t a b : ℝ} {x y : Space d}
    (hx : x∈K f R s) (hy : y∈K f R t) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a • x+b • y∈K f R (a*s+b*t) := by
  rcases ha.eq_or_lt with rfl|ha
  · have : b=1 := by linarith
    simpa [this] using hy
  rcases hb.eq_or_lt with rfl|hb
  · have : a=1 := by linarith
    simpa [this] using hx
  refine ⟨(convex_closedBall (0:Space d) R) hx.1 hy.1 ha.le hb.le hab,?_⟩
  change _≤f _
  have mix:=hf.logConcave x y a b ha hb hab
  apply le_trans _ mix
  have l:=Real.rpow_le_rpow (mul_nonneg (hf.nonneg 0) (exp_pos _).le) hx.2 ha.le
  have r:=Real.rpow_le_rpow (mul_nonneg (hf.nonneg 0) (exp_pos _).le) hy.2 hb.le
  have p:=mul_le_mul l r (Real.rpow_nonneg (mul_nonneg (hf.nonneg 0) (exp_pos _).le) _) (Real.rpow_nonneg (hf.nonneg x) _)
  rw [Real.mul_rpow (hf.nonneg 0) (exp_pos _).le,Real.mul_rpow (hf.nonneg 0) (exp_pos _).le,
    ←Real.exp_mul,←Real.exp_mul,mul_mul_mul_comm,←Real.rpow_add hf.mode_pos,hab,Real.rpow_one,←Real.exp_add] at p
  convert p using 2 <;> ring

theorem level_convex (hf : IsotropicDensity d f) (R s : ℝ) : Convex ℝ (K f R s) := by
  intro x hx y hy a b ha hb h
  convert level_combo hf hx hy ha hb h using 2
  rw [←add_mul,h,one_mul]

theorem level_symm (hf : IsotropicDensity d f) (R s : ℝ) (x : Space d) (hx : x∈K f R s) : -x∈K f R s := by
  refine ⟨by simpa [mem_closedBall,dist_zero_right] using hx.1,?_⟩
  change _≤f (-x);rw [hf.even];exact hx.2

theorem level_mono (hf : IsotropicDensity d f) (R : ℝ) : Monotone (layerVol f R) := fun s t h=>
  measureReal_mono (level_subset hf R h) (level_compact hf R t).measure_ne_top

theorem level_ratio (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) :
    AntitoneOn (fun s=>layerVol f R s/s^d) (Ioi 0) := by
  intro s hs t ht hst
  change 0<s at hs
  change 0<t at ht
  have non : 0≤s/t := div_nonneg hs.le ht.le
  have le : s/t≤1 := (div_le_one ht).mpr hst
  have sub : (s/t) • K f R t ⊆ K f R s := by
    rintro _ ⟨x,hx,rfl⟩
    have m:=level_combo hf hx (center_level hf hR (s:=0) le_rfl) non (sub_nonneg.mpr le) (show s/t+(1-s/t)=1 by ring)
    simpa only [smul_zero,add_zero,mul_zero,div_mul_cancel₀ _ ht.ne'] using m
  have m:=measureReal_mono (μ:=volume) sub (level_compact hf R s).measure_ne_top
  rw [Measure.real,Measure.addHaar_smul_of_nonneg volume non,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg non _)] at m
  simp only [finrank_euclideanSpace_fin,div_pow] at m
  change s^d/t^d*layerVol f R t≤layerVol f R s at m
  apply (div_le_div_iff₀ (pow_pos ht _) (pow_pos hs _)).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos ht _)] at m
  linarith only [m]

theorem width_attained (hf : IsotropicDensity d f) {R s : ℝ} (hR : 0≤R) (hs : 0≤s) (u : Space d) :
    ∃ x∈K f R s,⟪u,x⟫=width f R u s := by
  have compact : IsCompact ((fun x : Space d=>⟪u,x⟫) '' K f R s) := (level_compact hf R s).image (continuous_const.inner continuous_id (𝕜:=ℝ))
  exact compact.sSup_mem (Set.Nonempty.image _ ⟨0,center_level hf hR hs⟩)

theorem width_upper (hf : IsotropicDensity d f) {R s : ℝ} {x u : Space d} (hx : x∈K f R s) :
    ⟪u,x⟫≤width f R u s := le_csSup ((level_compact hf R s).image (continuous_const.inner continuous_id (𝕜:=ℝ))).bddAbove ⟨x,hx,rfl⟩

theorem width_mono (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) (u : Space d) :
    MonotoneOn (width f R u) (Ici 0) := by
  intro s hs t ht h
  obtain ⟨x,hx,e⟩:=width_attained hf hR hs u
  rw [←e];exact width_upper hf (level_subset hf R h hx)

theorem width_concave (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) (u : Space d) :
    ConcaveOn ℝ (Ici 0) (width f R u) := by
  refine ⟨convex_Ici 0,?_⟩
  intro s hs t ht a b ha hb hab
  obtain ⟨x,hx,ex⟩:=width_attained hf hR hs u
  obtain ⟨y,hy,ey⟩:=width_attained hf hR ht u
  have m:= width_upper (u:=u) hf (level_combo hf hx hy ha hb hab)
  simpa [inner_add_right,real_inner_smul_right,ex,ey,smul_eq_mul] using m

theorem supporting_line {f : ℝ→ℝ} (conc : ConcaveOn ℝ (Ici 0) f) (mon : MonotoneOn f (Ici 0)) (init : 0≤f 0) {a : ℝ} (ha : 0<a) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ A+B*a=f a ∧ ∀ s,0≤s→f s≤A+B*s := by
  let T := (fun s=>(f s-f a)/(s-a)) '' Ioi a
  have upper {x : ℝ} (hx : 0≤x) (hxa : x<a) : (f a-f x)/(a-x)∈upperBounds T := by
    rintro _ ⟨z,hz,rfl⟩;exact conc.slope_anti_adjacent hx (show 0≤z by linarith [show a<z from hz]) hxa hz
  have bed : BddAbove T := ⟨_,upper le_rfl ha⟩
  have ne : T.Nonempty := (nonempty_Ioi).image _
  let B:=sSup T
  have B0 : 0≤B := by
    obtain ⟨z,hz⟩:=ne
    have q:=le_csSup bed hz
    rcases hz with ⟨s,hs,rfl⟩
    exact (div_nonneg (sub_nonneg.mpr (mon ha.le (ha.trans hs).le hs.le)) (sub_nonneg.mpr hs.le)).trans q
  have b0:=csSup_le ne (upper le_rfl ha)
  change B≤(f a-f 0)/(a-0) at b0
  rw [le_div_iff₀ (by linarith)] at b0
  refine ⟨f a-B*a,B,by linarith,B0,by ring,?_⟩
  intro s hs
  rcases lt_trichotomy s a with h|rfl|h
  · have ub:=csSup_le ne (upper hs h)
    change B≤(f a-f s)/(a-s) at ub
    rw [le_div_iff₀ (sub_pos.mpr h)] at ub
    linarith
  · linarith
  · have lb : (f s-f a)/(s-a)≤B := le_csSup bed ⟨s,h,rfl⟩
    rw [div_le_iff₀ (sub_pos.mpr h)] at lb
    linarith

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Real Metric
open scoped RealInnerProductSpace
variable {d : ℕ} {f : Space d→ℝ}

theorem cutoff_integral {m v : ℝ} (hm : 0<m) (hv : 0≤v) (hvm : v≤m) :
    (∫ s,{r : ℝ | m*exp (-r)≤v}.indicator (fun r=>exp (-r)) s ∂positiveRay)=v/m := by
  rcases hv.eq_or_lt with rfl|hv
  · have emp : {r : ℝ | m*exp (-r)≤0}=∅ := by ext r;simp [not_le.mpr (mul_pos hm (exp_pos _))]
    simp [emp]
  let c:= -log (v/m)
  have c0 : 0≤c := neg_nonneg.mpr (log_nonpos (div_pos hv hm).le ((div_le_one hm).mpr hvm))
  have eq : {r : ℝ | m*exp (-r)≤v}=Ici c := by
    ext r;change m*exp (-r)≤v ↔ -log (v/m)≤r
    rw [mul_comm,←le_div_iff₀ hm,←exp_log (div_pos hv hm),exp_le_exp,log_exp];constructor <;> intro p <;> linarith
  rw [eq,integral_indicator measurableSet_Ici]
  change (∫ s,exp (-s) ∂(volume.restrict (Ioi 0)).restrict (Ici c))=_
  rw [Measure.restrict_restrict measurableSet_Ici]
  have it : (∫ s in Ici c ∩ Ioi 0,exp (-s))=exp (-c) := by
    rcases c0.eq_or_lt with e|h
    · rw [←e,inter_eq_right.mpr Ioi_subset_Ici_self,integral_exp_neg_Ioi]
    · have inc : Ici c⊆Ioi (0:ℝ) := fun x hx=>h.trans_le hx
      rw [inter_eq_left.mpr inc,integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  rw [it]
  simp [c,Real.exp_log (div_pos hv hm)]

/-- Layer cake after an exponential reparametrization of the level. The truncation by a closed
ball permits arbitrary continuous test functions, including unbounded directional squares. -/
theorem level_integral (hf : IsotropicDensity d f) (R : ℝ) {g : Space d→ℝ} (cg : Continuous g) :
    (∫ s, exp (-s)*(∫ x in K f R s,g x) ∂positiveRay)=
    (∫ x in closedBall 0 R, g x*f x)/f 0 := by
  let ν:=(volume : Measure (Space d)).restrict (closedBall 0 R)
  let μ:=positiveRay
  let S:={z : ℝ×Space d | f 0*exp (-z.1)≤f z.2}
  let H:=S.indicator (fun z=>exp (-z.1)*g z.2)
  have ms : MeasurableSet S := measurableSet_le (by fun_prop) (hf.measurable.comp measurable_snd)
  have ie : Integrable (fun s : ℝ=>exp (-s)) μ := by
    have h:=gamma_integrable 0
    simpa only [gammaTerm,pow_zero,mul_one] using (show Integrable (fun s=>gammaTerm 0 s) μ from h)
  have ig : Integrable g ν := cg.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  have hi : Integrable H (μ.prod ν) := (ie.mul_prod ig).indicator ms
  have left (s : ℝ) : (∫ x,H (s,x) ∂ν)=exp (-s)*(∫ x in K f R s,g x) := by
    let B:={x : Space d | f 0*exp (-s)≤f x}
    have mb : MeasurableSet B := measurableSet_le measurable_const hf.measurable
    change (∫ x,H (s,x) ∂ν)=_
    have eq (x) : H (s,x)=B.indicator (fun y=>exp (-s)*g y) x := by
      by_cases h:f 0*exp (-s)≤f x <;> simp [H,S,B,Set.indicator,h]
    simp_rw [eq]
    rw [integral_indicator mb]
    change (∫ x,exp (-s)*g x ∂(volume.restrict (closedBall 0 R)).restrict B)=_
    rw [Measure.restrict_restrict mb,integral_const_mul]
    rw [show B ∩ closedBall 0 R=K f R s from Set.inter_comm ..] 
  have right (x : Space d) : (∫ s,H (s,x) ∂μ)=g x*f x/f 0 := by
    have eq (s : ℝ) : H (s,x)=({r : ℝ | f 0*exp (-r)≤f x}.indicator (fun r=>exp (-r)) s)*g x := by
      by_cases h:f 0*exp (-s)≤f x <;> simp [H,S,Set.indicator,h]
    simp_rw [eq]
    rw [integral_mul_const,cutoff_integral hf.mode_pos (hf.nonneg x) (hf.mode x)];ring
  have sw := (integral_prod H hi).symm.trans (integral_prod_symm H hi)
  simp_rw [left,right] at sw
  rw [integral_div] at sw
  exact sw

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Real Metric Filter Topology
open scoped RealInnerProductSpace
variable {n : ℕ} {f : Space (n+1)→ℝ}

theorem truncated_moment (hf : IsotropicDensity (n+1) f) {R : ℝ} (hR : 0≤R)
    {u : Space (n+1)} (unit : ‖u‖=1) :
    3*(∫ x in closedBall 0 R,⟪u,x⟫^2*f x) ≤ (width f R u (level (n+1)))^2 * (∫ x in closedBall 0 R,f x) := by
  let a:=level (n+1)
  let V:=layerVol f R
  have non (s) : 0≤V s := ENNReal.toReal_nonneg
  have meas : Measurable V := (level_mono hf R).measurable
  have bounded (s : ℝ) (_ : 0<s) : |V s|≤volume.real (closedBall (0:Space (n+1)) R) := by
    rw [abs_of_nonneg (non _)]
    apply measureReal_mono (fun x hx=>hx.1) (isCompact_closedBall ..).measure_ne_top
  have w0 : 0≤width f R u 0 := by simpa using (width_upper (u:=u) hf (center_level hf hR (s:=0) le_rfl))
  obtain ⟨A,B,hA,hB,touch,dominates⟩:=supporting_line (width_concave hf hR u) (width_mono hf hR u) w0 (gamma_level (n+1)).1
  have dir (s : ℝ) (hs : 0≤s) :
      (∫ x in K f R s,⟪u,x⟫^2)≤(A+B*s)^2/3*V s := by
    apply directional_moment (level_compact hf R s) (level_convex hf R s) (level_symm hf R s) unit
    intro x hx
    have hi:=(width_upper (u:=u) hf hx).trans (dominates s hs)
    have lo:=(width_upper (u:=u) hf (level_symm hf R s x hx)).trans (dominates s hs)
    rw [inner_neg_right] at lo
    exact abs_le.mpr ⟨by linarith,hi⟩
  have repr (s:ℝ) : (A+B*s)^2*(exp (-s)*V s)=A^2*(gammaTerm 0 s*V s)+(2*A*B)*(gammaTerm 1 s*V s)+B^2*(gammaTerm 2 s*V s) := by simp [gammaTerm];ring
  have ir : Integrable (fun s=>(A+B*s)^2*(exp (-s)*V s)) positiveRay := by
    simp_rw [repr]
    exact (((volumeGamma_integrable 0 meas bounded).const_mul _).add ((volumeGamma_integrable 1 meas bounded).const_mul _)).add ((volumeGamma_integrable 2 meas bounded).const_mul _)
  have cmp : (∫ s,3*(exp (-s)*(∫ x in K f R s,⟪u,x⟫^2)) ∂positiveRay)≤
      ∫ s,(A+B*s)^2*(exp (-s)*V s) ∂positiveRay := by
    apply integral_mono_of_nonneg (.of_forall fun s=>by have e:=integral_nonneg (μ:=volume.restrict (K f R s)) (fun x=>sq_nonneg ⟪u,x⟫);positivity) ir
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    linarith only [mul_le_mul_of_nonneg_left (dir s hs.le) (exp_pos (-s)).le]
  have upper:=cmp.trans (layer_affine (n+1) meas bounded non (level_ratio hf hR) hA hB)
  have e1:=level_integral hf R (g:=fun _=>(1:ℝ)) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul] at e1
  have e2:=level_integral hf R (g:=fun x=>⟪u,x⟫^2) ((continuous_const.inner continuous_id (𝕜:=ℝ)).pow 2)
  rw [integral_const_mul,e2,touch] at upper
  change (∫ s,exp (-s)*V s ∂positiveRay)=_ at e1
  rw [e1] at upper
  field_simp [hf.mode_pos.ne'] at upper
  exact (div_le_div_iff_of_pos_right hf.mode_pos).mp upper

theorem full_moment (hf : IsotropicDensity (n+1) f) {u : Space (n+1)} (unit : ‖u‖=1) {b : ℝ}
    (bound : ∀ x, f 0*exp (-level (n+1))≤f x → ⟪u,x⟫≤b) : √3≤b := by
  have le (k : ℕ) : 3*(∫ x in closedBall 0 (k:ℝ),⟪u,x⟫^2*f x)≤b^2 := by
    have low:=truncated_moment hf (R:=(k:ℝ)) (by positivity) unit
    obtain ⟨x,hx,e⟩:=width_attained hf (R:=(k:ℝ)) (by positivity) (gamma_level (n+1)).1.le u
    have wle : width f k u (level (n+1))≤b := e ▸ bound x hx.2
    have wn : 0≤width f k u (level (n+1)) := by simpa using (width_upper (u:=u) hf (center_level hf (by positivity : 0≤(k:ℝ)) (gamma_level (n+1)).1.le))
    have massBound : (∫ x in closedBall 0 (k:ℝ),f x)≤1 := by rw [←hf.mass];exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
    apply low.trans
    simpa using mul_le_mul (sq_le_sq' (by linarith) wle) massBound (integral_nonneg hf.nonneg) (sq_nonneg b)
  let C:=fun k : ℕ=> closedBall (0:Space (n+1)) (k:ℝ)
  have union : ⋃ k,C k=univ := by
    ext x;constructor
    · intro _;trivial
    · intro _;obtain ⟨k,hk⟩:=exists_nat_ge ‖x‖;exact mem_iUnion.mpr ⟨k,by simpa [C,mem_closedBall,dist_zero_right] using hk⟩
  have limit:=tendsto_setIntegral_of_monotone (f:=fun x=>⟪u,x⟫^2*f x) (fun k : ℕ=>(isClosed_closedBall (x:=(0:Space (n+1))) (ε:=(k:ℝ))).measurableSet)
    (show Monotone C from fun i j h=>closedBall_subset_closedBall (Nat.cast_le.mpr h)) (hf.integrableSecond u).integrableOn
  rw [union,setIntegral_univ,hf.isotropic,unit,one_pow] at limit
  have endpt:=(le_of_tendsto (limit.const_mul 3) (.of_forall le))
  have bp := bound 0 (show f 0*exp (-level (n+1))≤f 0 from (center_level hf (R:=0) le_rfl (gamma_level (n+1)).1.le).2)
  simp only [inner_zero_right] at bp
  apply (Real.sqrt_le_iff).mpr
  exact ⟨bp,by linarith⟩

/-- The relative lower bound on the closed Euclidean ball, in every positive dimension. -/
theorem relative_bound (hf : IsotropicDensity (n+1) f) (x : Space (n+1)) (hx : ‖x‖≤√3) :
    exp (-level (n+1))*f 0≤f x := by
  let S:=f ⁻¹' Ici (f 0*exp (-level (n+1)))
  have cv : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    let R:=max ‖y‖ ‖z‖
    have ky:y∈K f R (level (n+1)) := ⟨by simpa [R,mem_closedBall,dist_zero_right] using (le_max_left ‖y‖ ‖z‖),hy⟩
    have kz:z∈K f R (level (n+1)) := ⟨by simpa [R,mem_closedBall,dist_zero_right] using (le_max_right ‖y‖ ‖z‖),hz⟩
    exact (level_convex hf R _ ky kz ha hb hab).2
  have mem : x∈S := by
    by_contra outside
    obtain ⟨g,c,small,large⟩:=geometric_hahn_banach_closed_point cv (hf.usc.isClosed_preimage _) outside
    let v:=(InnerProductSpace.toDual ℝ (Space (n+1))).symm g
    have ev (y : Space (n+1)) : ⟪v,y⟫=g y := InnerProductSpace.toDual_symm_apply
    have zS : 0∈S := (center_level hf (R:=0) le_rfl (gamma_level (n+1)).1.le).2
    have cp:=small 0 zS
    rw [map_zero] at cp
    have vn : v≠0 := by intro vz;have z:=ev x;rw [vz,inner_zero_left] at z;linarith
    have vp:=norm_pos_iff.mpr vn
    let u:=‖v‖⁻¹ • v
    have un : ‖u‖=1 := by simp [u,norm_smul,abs_of_pos vp,vp.ne']
    have eval (y) : ⟪u,y⟫=‖v‖⁻¹*g y := by rw [real_inner_smul_left,ev]
    have ge:=full_moment (u:=u) hf un (b:=‖v‖⁻¹*c) (by intro y hy;rw [eval];exact mul_le_mul_of_nonneg_left (small y hy).le (inv_pos.mpr vp).le)
    have xlt : ‖v‖⁻¹*c<⟪u,x⟫ := by rw [eval];exact mul_lt_mul_of_pos_left large (inv_pos.mpr vp)
    have norm:=real_inner_le_norm u x
    rw [un,one_mul] at norm
    linarith
  simpa only [mul_comm (exp _) (f 0)] using (show f 0*exp (-level (n+1))≤f x from mem)

end IsotropicRadius
end

section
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
end

section
namespace IsotropicRadius
open Real

/-- Both quantitative bounds in the main theorem hold at the closed endpoint. -/
theorem density_theorem {n : ℕ} {f : Space (n+1)→ℝ} (hf : IsotropicDensity (n+1) f)
    (x : Space (n+1)) (hx : ‖x‖≤√3) :
    exp (-level (n+1))*f 0≤f x ∧ exp (-√6)/√(2*π*exp 1)≤(f x)^(1/((n+1:ℕ):ℝ)) :=
  ⟨relative_bound hf x hx,absolute_bound hf x hx⟩

end IsotropicRadius
end

section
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
end

section
namespace RadiusSections
open Set MeasureTheory Real Filter Topology

theorem primitive_order {g : ℝ→ℝ} (continuous : Continuous g) {m : ℝ} (hm : 0<m) (low : ∀ x,m≤g x) (a : ℝ) :
    ∃ F : ℝ ≃o ℝ, (∀ x,F x=∫ t in a..x,g t) ∧ ∀ x,HasDerivAt F (g x) x := by
  let G:=fun x=>∫ t in a..x,g t
  have derivG (x) : HasDerivAt G (g x) x := intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable ..)
    continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have strict:=strictMono_of_hasDerivAt_pos derivG (fun x=>hm.trans_le (low x))
  have diff (x y : ℝ) (h:x≤y) : m*(y-x)≤G y-G x := by
    have h' := intervalIntegral.integral_mono_on (μ:=volume) h (continuous_const.intervalIntegrable ..) (continuous.intervalIntegrable ..) (fun r _=>low r)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h'
    have add:=intervalIntegral.integral_add_adjacent_intervals (continuous.intervalIntegrable (μ:=volume) a x) (continuous.intervalIntegrable (μ:=volume) x y)
    change _≤(∫ t in a..y,g t)-(∫ t in a..x,g t)
    linarith only [add,h']
  have sur : Function.Surjective G := by
    intro y
    let r:=|y|/m+1
    have pos : 0<r := by dsimp [r];positivity
    have scale : m*r=|y|+m := by dsimp [r];field_simp [hm.ne']
    have pole : G a=0 := by simp [G]
    have lo:=diff (a-r) a (by linarith)
    have hi:=diff a (a+r) (by linarith)
    have reach:=intermediate_value_Icc (f:=G) (show a-r≤a+r by linarith) (continuous_iff_continuousAt.mpr (fun x=>(derivG x).continuousAt)).continuousOn
    have h : y∈Icc (G (a-r)) (G (a+r)) := ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
    obtain ⟨x,_,hx⟩:=reach h;exact ⟨x,hx⟩
  exact ⟨strict.orderIsoOfSurjective G sur,fun _=>rfl,derivG⟩

theorem restricted_quantile {f : ℝ→ℝ} {a b : ℝ} (h : a<b) (hc : ContinuousOn f (Icc a b)) (positive : ∀ x∈Icc a b,0<f x) :
    let M:=∫ t in a..b,f t
    0<M ∧ ∃ F : ℝ→ℝ, StrictMono F ∧ ∀ s∈Ioo (0:ℝ) 1, F s∈Ioo a b ∧ HasDerivAt F (M/f (F s)) s := by
  let g:=fun x=>f (projIcc a b h.le x)
  have cg : Continuous g := hc.restrict.comp continuous_projIcc
  obtain ⟨x,hx,min⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.le) hc
  obtain ⟨P,eq,der⟩:=primitive_order cg (positive x hx) (fun t=>min (projIcc a b h.le t).property) a
  have agrees {x} (hx:x∈Icc a b) : g x=f x := by simp [g,projIcc_of_mem _ hx]
  let M:=∫ t in a..b,f t
  have left:P a=0 := by simp [eq]
  have right:P b=M := by rw [eq];apply intervalIntegral.integral_congr;intro t ht;exact agrees (by simpa [uIcc_of_le h.le] using ht)
  have M0 : 0<M := by rw [←left,←right];exact P.strictMono h
  let F:=fun s : ℝ=>P.symm (s*M)
  have slope (s : ℝ) : P (F s)=s*M := P.apply_symm_apply _
  refine ⟨M0,F,fun s t h=>P.symm.strictMono (mul_lt_mul_of_pos_right h M0),?_⟩
  intro s hs
  have hab : F s∈Ioo a b := by
    constructor
    · apply P.lt_iff_lt.mp;rw [left,slope];exact mul_pos hs.1 M0
    · apply P.lt_iff_lt.mp;rw [right,slope];simpa using mul_lt_mul_of_pos_right hs.2 M0
  refine ⟨hab,?_⟩
  have d1:=der (F s)
  rw [agrees ⟨hab.1.le,hab.2.le⟩] at d1
  apply HasDerivAt.of_comp_left (f:=P) (h:=fun t:ℝ=>t*M) (P.symm.continuous.comp (continuous_id.mul continuous_const)).continuousAt d1
  · simpa using (hasDerivAt_id s).mul_const M
  · exact (positive _ ⟨hab.1.le,hab.2.le⟩).ne'
  · exact .of_forall slope

theorem prekopa_intervals {f g h : ℝ→ℝ} {a b c d u v : ℝ} (hab : a<b) (hcd : c<d)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc c d))
    (fp : ∀ x∈Icc a b,0<f x) (gp : ∀ x∈Icc c d,0<g x) (hi : Integrable h) (hn : ∀ x,0≤h x)
    (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (cross : ∀ x∈Ioo a b, ∀ y∈Ioo c d,(f x)^u*(g y)^v≤h (u*x+v*y)) :
    (∫ x in a..b,f x)^u*(∫ y in c..d,g y)^v≤∫ z,h z := by
  let M:=∫ x in a..b,f x
  let N:=∫ y in c..d,g y
  obtain ⟨mp,P,pmono,p⟩:=restricted_quantile hab cf fp
  obtain ⟨np,Q,qmono,q⟩:=restricted_quantile hcd cg gp
  let H:=fun s=>u*P s+v*Q s
  let D:=fun s=>u*(M/f (P s))+v*(N/g (Q s))
  have der (s : ℝ) (hs : s∈Ioo 0 1) : HasDerivWithinAt H (D s) (Ioo 0 1) s :=
    (((p s hs).2.const_mul u).add ((q s hs).2.const_mul v)).hasDerivWithinAt
  have mon : MonotoneOn H (Ioo 0 1) := fun s _ t _ st=>add_le_add (mul_le_mul_of_nonneg_left (pmono.monotone st) hu.le) (mul_le_mul_of_nonneg_left (qmono.monotone st) hv.le)
  have integrate:=integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h
  have integ:=(integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h).mp hi.integrableOn
  have point (s : ℝ) (hs : s∈Ioo 0 1) : M^u*N^v≤D s*h (H s) := by
    have hp:=p s hs
    have hq:=q s hs
    have f0:=fp (P s) ⟨hp.1.1.le,hp.1.2.le⟩
    have g0:=gp (Q s) ⟨hq.1.1.le,hq.1.2.le⟩
    have am:=Real.geom_mean_le_arith_mean2_weighted hu.le hv.le (div_pos mp f0).le (div_pos np g0).le sum
    have comp:=cross _ hp.1 _ hq.1
    change _≤D s at am
    have inequality:=mul_le_mul am comp (mul_nonneg (Real.rpow_nonneg f0.le _) (Real.rpow_nonneg g0.le _)) ((by dsimp [D];positivity):0≤D s)
    rw [Real.div_rpow mp.le f0.le,Real.div_rpow np.le g0.le] at inequality
    convert inequality using 1 <;> try rfl
    dsimp only [M,N]
    field_simp [(Real.rpow_pos_of_pos f0 u).ne',(Real.rpow_pos_of_pos g0 v).ne']
  have comp:=setIntegral_mono_on (μ:=volume) (s:=Ioo 0 1) (f:=fun _=>(M^u*N^v)) (g:=fun x=>D x • h (H x))
    (integrableOn_const (by simp)) integ measurableSet_Ioo point
  simp only [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo] at comp
  simp only [smul_eq_mul] at integrate
  rw [←integrate] at comp
  apply le_trans _ (setIntegral_le_integral hi (.of_forall hn) (s:=H '' Ioo 0 1))
  simpa [smul_eq_mul] using comp

end RadiusSections
end

section
namespace RadiusSections
open Set MeasureTheory Real Filter Topology
def ConcaveDensity (f : ℝ→ℝ) := ∀ (x y a b : ℝ),0<a→0<b→a+b=1→(f x)^a*(f y)^b≤f (a*x+b*y)

theorem positivity_interval {f : ℝ→ℝ} (nn : ∀ x,0≤f x) (conc : ConcaveDensity f) (intg : Integrable f)
    (mpos : 0<∫ x,f x) (lower : BddBelow {x | 0<f x}) (upper : BddAbove {x | 0<f x}) :
    ∃ a b : ℝ, a<b ∧ (∀ x∈Ioo a b,0<f x) ∧ ContinuousOn f (Ioo a b) ∧ (∫ x in a..b,f x)=∫ x,f x := by
  let S:={x | 0<f x}
  have nS : S.Nonempty := by
    by_contra! he
    have zero : f=(fun _=>0) := funext fun x=>le_antisymm (le_of_not_gt (fun hx=> (Set.nonempty_iff_ne_empty.mp (show S.Nonempty from ⟨x,hx⟩)) he)) (nn _)
    rw [zero] at mpos;simp at mpos
  have cs : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl|ha
    · have : b=1 := by linarith
      simpa [this] using hy
    rcases hb.eq_or_lt with rfl|hb
    · have : a=1 := by linarith
      simpa [this] using hx
    exact (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)).trans_le (conc x y a b ha hb hab)
  let a:=sInf S
  let b:=sSup S
  have inPos : Ioo a b⊆S := by
    intro x hx
    obtain ⟨l,hl,hlx⟩:=exists_lt_of_csInf_lt nS hx.1
    obtain ⟨r,hr,hxr⟩:=exists_lt_of_lt_csSup nS hx.2
    exact cs.ordConnected.out hl hr ⟨hlx.le,hxr.le⟩
  have inc : S⊆Icc a b := fun x hx=>⟨csInf_le lower hx,le_csSup upper hx⟩
  have mass : (∫ t in Icc a b, f t)=∫ t,f t := by
    rw [←integral_indicator measurableSet_Icc]
    apply integral_congr_ae;filter_upwards with x
    by_cases hx : x∈Icc a b
    · simp [hx]
    · have z : f x=0 := (le_of_not_gt (fun h=>hx (inc h))).antisymm (nn _)
      simp [hx,z]
  have ab : a<b := by
    by_contra! hb
    have eq : b=a := hb.antisymm (csInf_le_csSup nS lower upper)
    rw [eq,Icc_self] at mass;simp at mass;linarith
  have lc : ConcaveOn ℝ S (fun x=>log (f x)) := by
    refine ⟨cs,?_⟩
    intro x hx y hy u v hu hv huv
    rcases hu.eq_or_lt with rfl|hu
    · have : v=1 := by linarith
      simp [this]
    rcases hv.eq_or_lt with rfl|hv
    · have : u=1 := by linarith
      simp [this]
    have h:=log_le_log (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)) (conc x y u v hu hv huv)
    simpa only [log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne',log_rpow hx,log_rpow hy,smul_eq_mul] using h
  have cc := continuous_exp.comp_continuousOn (lc.continuousOn_interior.mono (interior_maximal inPos isOpen_Ioo))
  refine ⟨a,b,ab,inPos,cc.congr (fun x hx=>(exp_log (inPos hx)).symm),?_⟩
  rw [intervalIntegral.integral_of_le ab.le,←integral_Icc_eq_integral_Ioc,mass]

theorem prekopa {f g h : ℝ→ℝ} (nf : ∀ x,0≤f x) (ng : ∀ x,0≤g x) (nh : ∀ x,0≤h x)
    (if' : Integrable f) (ig : Integrable g) (ih : Integrable h) (cf : ConcaveDensity f) (cg : ConcaveDensity g)
    (fl : BddBelow {x | 0<f x}) (fu : BddAbove {x | 0<f x}) (gl : BddBelow {x | 0<g x}) (gu : BddAbove {x | 0<g x})
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (cross : ∀ x y, (f x)^u*(g y)^v≤h (u*x+v*y)) :
    (∫ x,f x)^u*(∫ y,g y)^v≤∫ z,h z := by
  have nf0 : 0≤∫ x,f x := integral_nonneg nf
  have ng0 : 0≤∫ x,g x := integral_nonneg ng
  rcases nf0.eq_or_lt with z|fp
  · rw [←z,zero_rpow hu.ne',zero_mul];exact integral_nonneg nh
  rcases ng0.eq_or_lt with z|gp
  · rw [←z,zero_rpow hv.ne',mul_zero];exact integral_nonneg nh
  obtain ⟨a,b,ab,pf,fc,fmass⟩:=positivity_interval nf cf if' fp fl fu
  obtain ⟨c,d,cd,pg,gc,gmass⟩:=positivity_interval ng cg ig gp gl gu
  let left:=fun (l r e : ℝ)=>l+e*(r-l)/3
  let right:=fun (l r e : ℝ)=>r-e*(r-l)/3
  have sub {l r e : ℝ} (lr:l<r) (he:e∈Ioo 0 1) :
      left l r e<right l r e ∧ Icc (left l r e) (right l r e)⊆Ioo l r := by
    have p:=mul_pos he.1 (sub_pos.mpr lr)
    have q:=mul_lt_mul_of_pos_right he.2 (sub_pos.mpr lr)
    dsimp [left,right];constructor
    · linarith
    · rintro x ⟨h1,h2⟩;exact ⟨by linarith,by linarith⟩
  have bound {e : ℝ} (he:e∈Ioo 0 1) :
      (∫ x in left a b e..right a b e,f x)^u * (∫ x in left c d e..right c d e,g x)^v≤∫ z,h z := by
    have s:=sub ab he
    have t:=sub cd he
    exact prekopa_intervals s.1 t.1 (fc.mono s.2) (gc.mono t.2) (fun x hx=>pf x (s.2 hx)) (fun x hx=>pg x (t.2 hx))
      ih nh hu hv sum (fun x _ y _=>cross x y)
  have continuousInt {g : ℝ→ℝ} (gi : Integrable g) (l r : ℝ) :
      Continuous (fun e=>∫ x in left l r e..right l r e,g x) := by
    let G:=fun y=>∫ x in (0:ℝ)..y,g x
    have cG : Continuous G := intervalIntegral.continuous_primitive (fun a b=>gi.intervalIntegrable) 0
    have eq (e : ℝ) : (∫ x in left l r e..right l r e,g x)=G (right l r e)-G (left l r e) := by
      have h:=intervalIntegral.integral_add_adjacent_intervals (gi.intervalIntegrable (a:=0) (b:=left l r e)) (gi.intervalIntegrable (b:=right l r e))
      dsimp [G];linarith only [h]
    simp_rw [eq];apply Continuous.sub <;> apply cG.comp <;> dsimp [left,right] <;> fun_prop
  have cont := ((continuousInt if' a b).rpow_const fun _=>Or.inr hu.le).mul ((continuousInt ig c d).rpow_const fun _=>Or.inr hv.le)
  have close : (0:ℝ)∈closure (Ioo 0 1) := by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)];simp
  have h:=(closure_minimal (t:={e : ℝ | (∫ x in left a b e..right a b e,f x)^u*(∫ x in left c d e..right c d e,g x)^v≤∫ z,h z}) (fun e he=>bound he) (isClosed_le cont continuous_const)) close
  change (∫ x in left a b 0..right a b 0,f x)^u*(∫ x in left c d 0..right c d 0,g x)^v≤_ at h
  simpa [left,right,fmass,gmass] using h

end RadiusSections
end

section
namespace RadiusSections
open Set MeasureTheory Real
abbrev Plane (k : ℕ) := Fin k→ℝ

def Combine {E : Type*} [Add E] [SMul ℝ E] (u v : ℝ) (A B C : Set E) :=
  ∀ x∈A, ∀ y∈B,u • x+v • y∈C

def VolInequality (k : ℕ) := ∀ (A B C : Set (Plane k)),IsCompact A→IsCompact B→IsCompact C→
  Convex ℝ A→Convex ℝ B→Convex ℝ C→∀ u v : ℝ, 0<u→0<v→u+v=1→Combine u v A B C→
  (volume.real A)^u*(volume.real B)^v≤volume.real C

theorem profile_bounds {k : ℕ} {K : Set (ℝ×Plane k)} (ck : IsCompact K) :
    BddBelow {s | 0<sectionVolume K s} ∧ BddAbove {s | 0<sectionVolume K s} := by
  have sub : {s | 0<sectionVolume K s}⊆Prod.fst '' K := by
    intro s hs
    have ne : (vertical K s).Nonempty := by
      by_contra! emp;change 0<volume.real (vertical K s) at hs;simp [emp] at hs
    obtain ⟨z,hz⟩:=ne
    exact ⟨(s,z),hz,rfl⟩
  exact ⟨(ck.image continuous_fst).bddBelow.mono sub,(ck.image continuous_fst).bddAbove.mono sub⟩

theorem product_bm {k : ℕ} (ind : VolInequality k) {A B C : Set (ℝ×Plane k)}
    (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C) (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) :
    (volume.real A)^u*(volume.real B)^v≤volume.real C := by
  have cross {A B C : Set (ℝ×Plane k)} (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C)
      (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
      {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) (s t : ℝ) :
      (sectionVolume A s)^u*(sectionVolume B t)^v≤sectionVolume C (u*s+v*t) := by
    apply ind _ _ _ (vertical_compact ca _) (vertical_compact cb _) (vertical_compact cc _)
      (vertical_convex va _) (vertical_convex vb _) (vertical_convex vc _) _ _ hu hv sum
    intro x hx y hy
    exact mix (s,x) hx (t,y) hy
  have logc {K : Set (ℝ×Plane k)} (ck : IsCompact K) (cv : Convex ℝ K) : ConcaveDensity (sectionVolume K) := by
    intro s t u v hu hv hab
    apply cross ck ck ck cv cv cv hu hv hab _ s t
    exact fun _ hx _ hy=>cv hx hy hu.le hv.le hab
  obtain ⟨af,am⟩:=mass_projection ca
  obtain ⟨bf,bm⟩:=mass_projection cb
  obtain ⟨cf,cm⟩:=mass_projection cc
  rw [←am,←bm,←cm]
  exact prekopa (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg)
    af bf cf (logc ca va) (logc cb vb) (profile_bounds ca).1 (profile_bounds ca).2
    (profile_bounds cb).1 (profile_bounds cb).2 hu hv sum (cross ca cb cc va vb vc hu hv sum mix)

theorem brunn (k : ℕ) : VolInequality k := by
  induction k with
  | zero =>
    intro A B C ca cb cc va vb vc u v hu hv sum mix
    rcases A.eq_empty_or_nonempty with rfl|na
    · simp [Real.zero_rpow hu.ne',Measure.real]
    rcases B.eq_empty_or_nonempty with rfl|nb
    · simp [Real.zero_rpow hv.ne',Measure.real]
    have nc : C.Nonempty := ⟨_,mix _ na.choose_spec _ nb.choose_spec⟩
    have all (D : Set (Plane 0)) (ne : D.Nonempty) : D=univ := Subsingleton.eq_univ_of_nonempty ne
    rw [all A na,all B nb,all C nc]
    simp [Measure.real,Measure.volume_pi_eq_dirac (0:Plane 0)]
  | succ n ind =>
    intro A B C ca cb cc va vb vc u v hu hv sum mix
    let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0
    have p:=volume_preserving_piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0
    have cont : Continuous E := (continuous_apply 0).prodMk (continuous_pi fun i=>continuous_apply ((0:Fin (n+1)).succAbove i))
    have combo (x y : Plane (n+1)) (a b : ℝ) : E (a • x+b • y)=a • E x+b • E y := rfl
    have convexImage {D : Set (Plane (n+1))} (hc : Convex ℝ D) : Convex ℝ (E '' D) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
      exact ⟨_,hc hx hy ha hb hab,combo ..⟩
    have volImage (D : Set (Plane (n+1))) : volume.real (E '' D)=volume.real D := by
      have eq:=p.setIntegral_image_emb E.measurableEmbedding (fun _=>(1:ℝ)) D
      simpa [E] using eq
    rw [←volImage A,←volImage B,←volImage C]
    apply product_bm ind (ca.image cont) (cb.image cont) (cc.image cont) (convexImage va) (convexImage vb) (convexImage vc) hu hv sum
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,mix _ hx _ hy,combo ..⟩

end RadiusSections
end

section
namespace RadiusSections
open IsotropicRadius MeasureTheory Real Set
open scoped RealInnerProductSpace Pointwise

theorem euclidean_bm {k : ℕ} {A B C : Set (Space k)} (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C) {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (combine : Combine u v A B C) : (volume.real A)^u*(volume.real B)^v≤volume.real C := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k=>ℝ)
  have hp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have eq (S : Set (Space k)) : volume.real (e '' S)=volume.real S := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hp.setIntegral_image_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun _=>(1:ℝ)) S
  rw [←eq A,←eq B,←eq C]
  apply brunn k _ _ _ (ca.image e.continuous) (cb.image e.continuous) (cc.image e.continuous)
    (va.linear_image e.toLinearMap) (vb.linear_image e.toLinearMap) (vc.linear_image e.toLinearMap) u v hu hv sum
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,combine _ hx _ hy,by simp⟩

section BodyData

theorem finite_space {k : ℕ} : FiniteDimensional ℝ (Space k) := inferInstance
theorem borel_space {k : ℕ} : BorelSpace (Space k) := inferInstance
attribute [local instance 2000] finite_space borel_space

def normalizedSection {d k : ℕ} (K : Set (Space d×Space k)) (L : ℝ) (x : Space d) :=
  L^d*sectionVolume K (L • x)

def BodyIsotropy {d k : ℕ} (K : Set (Space d×Space k)) (L : ℝ) :=
  ∀ (u : Space d) (v : Space k), (∫ p in K,((∑ i,p.1 i*u i)+(∑ i,p.2 i*v i))^2)=L^2*(‖u‖^2+‖v‖^2)

end BodyData

theorem section_density {d k : ℕ} {K : Set (Space d×Space k)} (ck : IsCompact K) (cv : Convex ℝ K)
    (sym : ∀ p∈K,-p∈K) (vol : volume.real K=1) {L : ℝ} (hL : 0<L) (isot : BodyIsotropy K L) :
    IsotropicDensity d (normalizedSection K L) := by
  let g:=sectionVolume K
  have cn := section_usc ck
  obtain ⟨intg,mass⟩:=mass_projection ck
  have pos : 0<L^d := pow_pos hL _
  have Dusc : UpperSemicontinuous (normalizedSection K L) := by
    have cs : UpperSemicontinuous (fun x : Space d=>g (L • x)) := cn.comp (show Continuous (fun x : Space d=>L • x) by fun_prop)
    intro x b hb
    change L^d*g (L • x)<b at hb
    have neigh:=cs x (b/(L^d)) ((lt_div_iff₀ pos).mpr (by simpa [mul_comm] using hb))
    filter_upwards [neigh] with y hy
    change L^d*g (L • y)<b
    simpa [mul_comm] using (lt_div_iff₀ pos).mp hy
  have moments (u : Space d) : Integrable (fun x=>⟪u,x⟫^2*g x) ∧ (∫ x,⟪u,x⟫^2*g x)=L^2*‖u‖^2 := by
    have pr:=projection_integral ck (g:=fun x=>⟪u,x⟫^2) ((continuous_const.inner continuous_id (𝕜:=ℝ)).pow 2)
    exact ⟨pr.1,pr.2.trans (by simpa [PiLp.inner_apply,real_inner_comm] using isot u 0)⟩
  have scale (u x : Space d) : ⟪u,x⟫^2*normalizedSection K L x=(L^d/L^2)*(⟪u,L • x⟫^2*g (L • x)) := by
    simp only [normalizedSection,g,real_inner_smul_right];field_simp [hL.ne']
  refine ⟨fun x=>mul_nonneg pos.le ENNReal.toReal_nonneg,Dusc.measurable,Dusc,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have negS (y : Space d) : vertical K (-y)= -vertical K y := by
      ext z;change (-y,z)∈K ↔ (y,-z)∈K
      constructor <;> intro p <;> simpa using sym _ p
    simp [normalizedSection,sectionVolume,smul_neg,negS,Measure.real]
  · intro x y u v hu hv hab
    have c:=euclidean_bm (vertical_compact ck (L • x)) (vertical_compact ck (L • y)) (vertical_compact ck (L • (u • x+v • y)))
      (vertical_convex cv _) (vertical_convex cv _) (vertical_convex cv _) hu hv hab (by
        intro p hp q hq
        have m:=cv (x:=(L • x,p)) hp (y:=(L • y,q)) hq hu.le hv.le hab
        change (u • (L • x)+v • (L • y),u • p+v • q)∈K at m
        change (L • (u • x+v • y),u • p+v • q)∈K
        simpa only [smul_add,smul_comm L u,smul_comm L v] using m)
    unfold normalizedSection
    rw [Real.mul_rpow pos.le (show 0≤sectionVolume K (L • x) from ENNReal.toReal_nonneg),Real.mul_rpow pos.le (show 0≤sectionVolume K (L • y) from ENNReal.toReal_nonneg),mul_mul_mul_comm,←Real.rpow_add pos,hab,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left c pos.le
  · exact (intg.comp_smul hL.ne').const_mul _
  · unfold normalizedSection
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume _ L (hR:=hL.le),finrank_euclideanSpace_fin,
      smul_eq_mul,mass,vol,mul_one,mul_inv_cancel₀ pos.ne']
  · intro u;simp_rw [scale];exact ((moments u).1.comp_smul hL.ne').const_mul _
  · intro u;simp_rw [scale]
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (fun y=>⟪u,y⟫^2*g y) L (hR:=hL.le),
      finrank_euclideanSpace_fin,smul_eq_mul,(moments u).2]
    field_simp [hL.ne']

/-- The noncentral section estimate in orthogonal coordinates. The first factor is the plane
of translations, and each fiber carries Lebesgue measure on its actual complementary plane. -/
theorem section_lower {n k : ℕ} {K : Set (Space (n+1)×Space k)} (ck : IsCompact K) (cv : Convex ℝ K)
    (sym : ∀ p∈K,-p∈K) (vol : volume.real K=1) {L : ℝ} (hL : 0<L) (isot : BodyIsotropy K L)
    (y : Space (n+1)) (hy : ‖y‖≤√3*L) :
    exp (-√6)/(L*√(2*π*exp 1)) ≤ (volume.real {z : Space k | (y,z)∈K})^(1/((n+1:ℕ):ℝ)) := by
  let x:=L⁻¹ • y
  have norm : ‖x‖≤√3 := by
    rw [show ‖x‖=‖y‖/L by simp [x,norm_smul,abs_of_pos hL,div_eq_mul_inv,mul_comm]]
    exact (div_le_iff₀ hL).mpr hy
  have lb:=absolute_bound (section_density ck cv sym vol hL isot) x norm
  have eq : L • x=y := by simp [x,smul_smul,hL.ne']
  rw [normalizedSection,eq,Real.mul_rpow (pow_nonneg hL.le _) (show 0≤sectionVolume K y from ENNReal.toReal_nonneg),
    ←Real.rpow_natCast,←Real.rpow_mul hL.le,mul_one_div_cancel (show ((n+1:ℕ):ℝ)≠0 by positivity),Real.rpow_one] at lb
  change _≤(sectionVolume K y)^_
  rw [show exp (-√6)/(L*√(2*π*exp 1))=(exp (-√6)/√(2*π*exp 1))/L by ring]
  apply (div_le_iff₀ hL).mpr;simpa [mul_comm] using lb

end RadiusSections
end
