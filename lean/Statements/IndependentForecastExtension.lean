module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section

section
namespace DependentForecast
open Set Filter TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : Type*}

/-- The convex hull of a connected set in a linked level set remains in that linked
level set. A continuous linear identification equation maps a connected set into an interval. -/
theorem connected_hull {D C : Set E} (cv : Convex ℝ D) (sub : C ⊆ D) (cc : IsPreconnected C)
    (report : E → R) (H : R → E →L[ℝ] ℝ)
    (ident : ∀ q∈D, ∀ a, H a q = 0 ↔ report q=a) (link : R → ℝ) (r : ℝ)
    (level : ∀ x∈C, link (report x)=r) :
    convexHull ℝ C ⊆ {x | x∈D ∧ link (report x)=r} := by
  intro z hz
  have zd := convexHull_min sub cv hz
  let f := H (report z)
  have imageConvex : Convex ℝ (f '' C) :=
    convex_iff_ordConnected.mpr (cc.image f f.continuous.continuousOn).ordConnected
  have mem : f z ∈ f '' C := by
    have inHull : f z ∈ f.toLinearMap '' convexHull ℝ C := ⟨z,hz,rfl⟩
    rw [f.toLinearMap.image_convexHull] at inHull
    change f z ∈ convexHull ℝ (f '' C) at inHull
    rwa [imageConvex.convexHull_eq] at inHull
  obtain ⟨w,hw,eq⟩ := mem
  have zero : f z=0 := (ident z zd _).mpr rfl
  have rep := (ident w (sub hw) _).mp (eq.trans zero)
  exact ⟨zd, (congrArg link rep).symm.trans (level w hw)⟩

/-- A convex cone on an open portion of a hyperplane and a point off it has
nonempty interior. Radial projection gives the open neighborhood explicitly. -/
theorem cone_has_interior {D C : Set E} (op : IsOpen D) (x y : E) (hx : x∈D)
    (f : E →L[ℝ] ℝ) (fx : f x=0) (fy : f y≠0) (cy : y∈C)
    (base : ∀ w∈D, f w=0 → w∈C) : (interior (convexHull ℝ C)).Nonempty := by
  let m : E := (1/2:ℝ) • (x+y)
  have fm : f m = f y / 2 := by simp [m,map_add,fx,smul_eq_mul,div_eq_inv_mul]
  let t (z : E) := f y/(f y-f z)
  have tm : t m=2 := by dsimp [t]; rw [fm]; field_simp; ring
  have ct : ContinuousAt t m := continuousAt_const.div (continuousAt_const.sub f.continuous.continuousAt)
    (by rw [fm]; intro e; apply fy; linarith)
  let project (z : E) := y+t z • (z-y)
  have pm : project m=x := by
    dsimp only [project]; rw [tm]; dsimp [m]; module
  have cp : ContinuousAt project m :=
    continuousAt_const.add (ct.smul (continuousAt_id.sub continuousAt_const))
  have nearBase : ∀ᶠ z in 𝓝 m, project z∈D := cp (op.mem_nhds (pm ▸ hx))
  have nearT : ∀ᶠ z in 𝓝 m, 1<t z := ct (lt_mem_nhds (by rw [tm]; norm_num))
  refine ⟨m,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [nearBase,nearT] with z hz ht
  have nz : f y-f z ≠ 0 := by intro e; simp [t,e] at ht; linarith
  have pr : f (project z)=0 := by
    dsimp [project,t]
    simp only [map_add,map_sub,map_smul,smul_eq_mul]
    field_simp
    ring
  have tp := lt_trans zero_lt_one ht
  have it := inv_pos.mpr tp
  have il : (t z)⁻¹ ≤ 1 := (inv_le_one₀ tp).mpr ht.le
  have inHull := (convex_convexHull ℝ C) (subset_convexHull ℝ C cy)
    (subset_convexHull ℝ C (base _ hz pr)) (sub_nonneg.mpr il) it.le
    (show (1-(t z)⁻¹)+(t z)⁻¹=1 by ring)
  have eq : (1-(t z)⁻¹) • y+(t z)⁻¹ • project z = z := by
    dsimp [project]
    rw [smul_add, smul_smul, inv_mul_cancel₀ tp.ne', one_smul,sub_smul,one_smul]
    abel
  rwa [eq] at inHull

/-- Only countably many linked levels have nonempty interior. On every other level a
connected curve consisting of that level lies wholly in one scalar report fiber. -/
theorem exceptional_levels [SeparableSpace E] {D : Set E} (op : IsOpen D) (cv : Convex ℝ D)
    (report : E → R) (H : R → E →L[ℝ] ℝ)
    (ident : ∀ q∈D, ∀ a, H a q=0 ↔ report q=a) (link : R→ℝ) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ {r}, r∉bad → ∀ {C : Set E}, C⊆D →
      IsPreconnected C → (∀ z∈C, link (report z)=r) →
      ∀ x∈C, ∀ y∈C, report x=report y := by
  let L (r : ℝ) := {x | x∈D ∧ link (report x)=r}
  let bad := {r | (interior (L r)).Nonempty}
  have dis : bad.PairwiseDisjoint L := by
    intro i _ j _ ne
    exact disjoint_left.mpr (fun _ hi hj => ne (hi.2.symm.trans hj.2))
  refine ⟨bad,dis.countable_of_nonempty_interior (fun _ h => h),?_⟩
  intro r good C sub cc level x cx y cy
  by_contra ne
  let f := H (report x)
  let F : Set E := D ∩ {z | f z=0}
  have here : x∈F := ⟨sub cx,(ident x (sub cx) _).mpr rfl⟩
  have kerConvex : Convex ℝ {z | f z=0} := (LinearMap.ker f.toLinearMap).convex
  have conn : IsPreconnected (C∪F) := cc.union' ⟨x,cx,here⟩ (cv.inter kerConvex).isPreconnected
  have hs : C ∪ F ⊆ D := union_subset sub inter_subset_left
  have same : ∀ z∈C∪F,link (report z)=r := by
    intro z hz
    rcases hz with h|h
    · exact level z h
    · rw [(ident z h.1 _).mp h.2]; exact level x cx
  have widen := cone_has_interior op x y (sub cx) f here.2
    (fun e => ne ((ident y (sub cy) _).mp e).symm) (Or.inl cy : y∈C∪F)
    (fun z hz h => Or.inr ⟨hz,h⟩)
  exact good (widen.mono (interior_mono (connected_hull cv hs conn report H ident link r same)))

end DependentForecast
end

section
namespace DependentForecast
open Finset Set

abbrev Letter := Fin 3
abbrev Vect := Letter → ℝ
abbrev Joint := (Letter × Letter) → ℝ
abbrev Dist (ι : Type) [Fintype ι] := ↥(stdSimplex ℝ ι)

def center : Vect := fun _ => 1/3
def dirU : Vect := ![1/2,-1/2,0]
def dirV : Vect := ![-1/2,-1/2,1]

def margin (u v : ℝ) : Vect := fun i => center i + u*dirU i+v*dirV i
def tensor (p q : Vect) : Joint := fun z => p z.1*q z.2
def curve (r u : ℝ) : Joint := tensor (margin u (r*(u^2+1/6))) (margin u (r*(u^2+1/6)))

def interval : Set ℝ := Icc (-(1/8)) (1/8)
def levels : Set ℝ := Ioo 0 (1/4)

theorem margin_law {u r : ℝ} (hu : u∈interval) (hr : r∈levels) :
    margin u (r*(u^2+1/6)) ∈ stdSimplex ℝ Letter ∧ ∀ i, 0 < margin u (r*(u^2+1/6)) i := by
  obtain ⟨lo,hi⟩ := hu
  obtain ⟨rp,rs⟩ := hr
  have square : u^2 ≤ (1/8:ℝ)^2 := sq_le_sq' lo hi
  have vpos : 0 < r*(u^2+1/6) := by positivity
  have vbound : r*(u^2+1/6) < 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_left square rp.le]
  have pos (i : Letter) : 0 < margin u (r*(u^2+1/6)) i := by
    fin_cases i <;> norm_num [margin,center,dirU,dirV] <;> linarith
  exact ⟨⟨fun i => (pos i).le, by simp [Fin.sum_univ_three,margin,center,dirU,dirV];ring⟩,pos⟩

theorem continuous_curve (r : ℝ) : Continuous (curve r) := by
  unfold curve
  apply continuous_pi
  intro ij
  unfold tensor margin
  fun_prop

def star : Joint := tensor center center - (1/6:ℝ) • tensor dirU dirU +
    (1/18:ℝ) • tensor dirV dirV

theorem star_positive (ij : Letter × Letter) : 0 < star ij := by
  obtain ⟨i,j⟩ := ij
  fin_cases i <;> fin_cases j <;> norm_num [star,tensor,dirU,dirV,center,Pi.smul_apply]

theorem expansion (u v : ℝ) : tensor (margin u v) (margin u v) =
    tensor center center + u • (tensor center dirU + tensor dirU center) +
    v • (tensor center dirV+tensor dirV center) + u^2 • tensor dirU dirU +
    (u*v) • (tensor dirU dirV+tensor dirV dirU) + v^2 • tensor dirV dirV := by
  funext ij; simp [tensor,margin];ring

/-- A quadratic form vanishing on one nonzero parabolic level annihilates the same
positive joint array for every level. Five points suffice to compare coefficients. -/
theorem curve_annihilates_star (H : Joint →L[ℝ] ℝ) {r : ℝ} (rp : r ≠ 0)
    (hz : ∀ u∈interval,H (curve r u)=0) : H star=0 := by
  let A := H (tensor center center)
  let B := H (tensor center dirU + tensor dirU center)
  let C := H (tensor center dirV + tensor dirV center)
  let D := H (tensor dirU dirU)
  let E := H (tensor dirU dirV + tensor dirV dirU)
  let F := H (tensor dirV dirV)
  have vanish (u : ℝ) (h : u∈interval) :
      A+u*B+r*(u^2+1/6)*C+u^2*D+(u*(r*(u^2+1/6)))*E+(r*(u^2+1/6))^2*F=0 := by
    have H0 := hz u h
    unfold curve at H0
    rw [expansion] at H0
    simpa only [A,B,C,D,E,F,map_add,map_smul,smul_eq_mul] using H0
  have h0 := vanish 0 (by norm_num [interval])
  have h1 := vanish (1/16) (by norm_num [interval])
  have h2 := vanish (1/8) (by norm_num [interval])
  have hn1 := vanish (-1/16) (by norm_num [interval])
  have hn2 := vanish (-1/8) (by norm_num [interval])
  have fourth : r^2*F=0 := by
    linear_combination (8192/3)*(hn2-4*hn1+6*h0-4*h1+h2)
  have f0 := (mul_eq_zero.mp fourth).resolve_left (pow_ne_zero 2 rp)
  rw [f0] at h0 h1 hn1
  have second : D+r*C=0 := by linear_combination 128*(hn1-2*h0+h1)
  have central : A-D/6+F/18=0 := by linarith
  unfold star
  simpa only [A,D,F,map_sub,map_add,map_smul,smul_eq_mul,div_eq_inv_mul,mul_one] using central

end DependentForecast
end

section
namespace DependentForecast
open Finset Set
open scoped ContDiff

def independent (p : Dist Letter) : Dist (Letter × Letter) :=
  ⟨tensor p.val p.val, fun z => mul_nonneg (p.property.1 z.1) (p.property.1 z.2), by
    rw [Fintype.sum_prod_type]
    change ∑ i, ∑ j, p.val i*p.val j=1
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) p.property.2
    rw [←Finset.mul_sum,p.property.2,mul_one]⟩

def mean (q : Dist (Letter × Letter)) (g : Joint) : ℝ := ∑ z, g z*q.val z

def target (p : Dist Letter) : ℝ := (p.val 2-1/3)/((p.val 0-p.val 1)^2+1/6)
def delta : Vect := ![1,-1,0]
def coeffB (ij : Letter × Letter) := 1/6 + delta ij.1 * delta ij.2
def coeffA (ij : Letter × Letter) : ℝ :=
  ((if ij.1=2 then 1 else 0)+(if ij.2=2 then 1 else 0))/2-1/3

def score (r : ℝ) : Joint := fun z => coeffB z*r^2-2*coeffA z*r
def moment (r : ℝ) : Joint := fun z => coeffA z-r*coeffB z

theorem pair_expectations (p : Dist Letter) :
    mean (independent p) coeffA = p.val 2-1/3 ∧
    mean (independent p) coeffB = (p.val 0-p.val 1)^2+1/6 := by
  have sum := p.property.2
  rw [Fin.sum_univ_three] at sum
  have last : p.val 2=1-p.val 0-p.val 1 := by linarith
  constructor <;> simp [mean,independent,tensor,coeffA,coeffB,delta,Fintype.sum_prod_type,
    Fin.sum_univ_three,last] <;> ring

theorem smooth_target : ∃ T : Vect → ℝ, ContDiff ℝ ∞ T ∧ ∀ p : Dist Letter, T p.val=target p := by
  refine ⟨fun x => (x 2-1/3)/((x 0-x 1)^2+1/6),?_,fun _ => rfl⟩
  fun_prop (disch := intro x; positivity)

/-- Smooth two-observation identification and strict elicitation on the whole simplex. -/
theorem independent_elicitation (p : Dist Letter) :
    (∀ r, mean (independent p) (moment r)=0 ↔ r=target p) ∧
    (∀ r ≠ target p, mean (independent p) (score (target p)) < mean (independent p) (score r)) ∧
    (∀ z, ContDiff ℝ ∞ (fun r => moment r z) ∧ ContDiff ℝ ∞ (fun r => score r z)) := by
  let q := independent p
  let a := p.val 2-1/3
  let b := (p.val 0-p.val 1)^2+1/6
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨ea,eb⟩ := pair_expectations p
  change mean q coeffA = a at ea
  change mean q coeffB = b at eb
  have em (r : ℝ) : mean q (moment r) = a-r*b := by
    unfold mean moment at *
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]
    rw [ea,eb]
  have es (r : ℝ) : mean q (score r) = r^2*b-(2*r)*a := by
    change (∑ z, (coeffB z*r^2-2*coeffA z*r)*q.val z)=_
    have pt (z) : (coeffB z*r^2-2*coeffA z*r)*q.val z =
        r^2*(coeffB z*q.val z)-(2*r)*(coeffA z*q.val z) := by ring
    simp_rw [pt]
    rw [sum_sub_distrib,← mul_sum,← mul_sum]
    exact congrArg₂ (fun b a => r^2*b-2*r*a) eb ea
  refine ⟨?_,?_,?_⟩
  · intro r
    change mean q (moment r) = 0 ↔ r = a/b
    rw [em,eq_div_iff hb.ne']
    constructor <;> intro h <;> linarith
  · intro r neq
    change mean q (score (a/b)) < mean q (score r)
    rw [es,es,←sub_pos]
    have eq : r^2*b-2*r*a-((a/b)^2*b-2*(a/b)*a) = b*(r-a/b)^2 := by field_simp; ring
    rw [eq]
    exact mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr neq))
  · intro z
    unfold moment score
    exact ⟨by fun_prop,by fun_prop⟩

def orthant : Set Joint := {q | ∀ z, 0<q z}

open scoped Classical in
def normalize (q : Joint) : Dist (Letter × Letter) :=
  if h : q∈orthant then
    ⟨fun z => q z / ∑ w,q w, fun z => div_nonneg (h z).le (sum_nonneg fun i _ => (h i).le), by
      have pos := sum_pos (s:=univ) (fun i _ => h i) univ_nonempty
      simp [div_eq_mul_inv,← sum_mul,pos.ne']⟩
  else stdSimplex.barycenter

def plane (V : Joint) : Joint →L[ℝ] ℝ :=
  ∑ i, V i • (ContinuousLinearMap.proj i : Joint →L[ℝ] ℝ)

theorem plane_apply (V q : Joint) : plane V q = ∑ i,V i*q i := by
  simp [plane,ContinuousLinearMap.sum_apply]

theorem normalized_mean (q : Joint) (hq : q∈orthant) (V : Joint) :
    mean (normalize q) V = plane V q / ∑ z,q z := by
  simp only [mean,normalize,dif_pos hq,plane_apply,div_eq_mul_inv,←mul_assoc,←sum_mul]

theorem normalize_law (p : Dist (Letter × Letter)) (hp : p.val∈orthant) : normalize p.val=p := by
  apply Subtype.ext
  funext z
  simp [normalize,hp,p.property.2]

theorem curve_product {r u : ℝ} (hr : r∈levels) (hu : u∈interval) :
    curve r u ∈ orthant ∧ ∃ p : Dist Letter,
      (independent p).val=curve r u ∧ target p=r := by
  obtain ⟨lawful,pos⟩ := margin_law hu hr
  let p : Dist Letter := ⟨_,lawful⟩
  refine ⟨fun z => mul_pos (pos z.1) (pos z.2),p,rfl,?_⟩
  change ((margin u _ 2)-1/3) / ((margin u _ 0-margin u _ 1)^2+1/6)=r
  have den : 0<(margin u (r*(u^2+1/6)) 0-margin u (r*(u^2+1/6)) 1)^2+1/6 := by positivity
  apply (div_eq_iff den.ne').mpr
  norm_num [margin,center,dirU,dirV] <;> ring_nf <;> simp

/-- A one-observation scalar identification equation on all paired outcome laws cannot
extend the iid forecast, even with an arbitrary relabelling and arbitrary final link. -/
theorem no_dependent_extension {R : Type*} (report : Dist (Letter × Letter) → R)
    (V : R → Joint)
    (identify : ∀ q a, mean q (V a)=0 ↔ report q=a) (link : R → ℝ) :
    ¬∀ p : Dist Letter, link (report (independent p))=target p := by
  intro agrees
  let rho := report ∘ normalize
  let H := fun a => plane (V a)
  have ids (q : Joint) (hq : q∈orthant) (a) : H a q=0 ↔ rho q=a := by
    change plane (V a) q=0 ↔ report (normalize q)=a
    rw [← identify (normalize q) a,normalized_mean q hq]
    rw [div_eq_zero_iff]
    have pos := sum_pos (s:=univ) (fun i _ => hq i) univ_nonempty
    simp [H,pos.ne']
  have op : IsOpen orthant := by
    change IsOpen {q : Joint | ∀ i, 0<q i}
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have cv : Convex ℝ orthant := by
    intro p hp q hq a b ha hb hab z
    change 0<a*p z+b*q z
    rcases ha.eq_or_lt with ha | ha
    · rw [←ha,zero_mul,zero_add]; exact mul_pos (by linarith) (hq z)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hp z)) (mul_nonneg hb (hq z).le)
  obtain ⟨bad,count,good⟩ := exceptional_levels op cv rho H ids link
  have unc : ¬levels.Countable := by rw [levels,Cardinal.Real.Ioo_countable_iff]; norm_num
  have outside (S : Set ℝ) (h : S.Countable) : ∃ r∈levels, r∉S := by
    by_contra! no; exact unc (h.mono no)
  obtain ⟨r,hr,gr⟩ := outside bad count
  obtain ⟨s,hs,gs⟩ := outside (insert r bad) (count.insert _)
  have collapsed (v : ℝ) (hv : v∈levels) (gv : v∉bad) : link (rho star)=v := by
    let C := curve v '' interval
    have sub : C⊆orthant := by rintro _ ⟨u,hu,rfl⟩; exact (curve_product hv hu).1
    have conn : IsPreconnected C := isPreconnected_Icc.image _ (continuous_curve v).continuousOn
    have same (x : Joint) (hx : x∈C) : link (rho x)=v := by
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨pos,p,eq,tr⟩ := curve_product hv hu
      rw [←eq] at pos ⊢
      change link (report (normalize (independent p).val))=v
      rw [normalize_law _ pos,agrees,tr]
    have mem : curve v 0∈C := ⟨0,by norm_num [interval],rfl⟩
    let a := rho (curve v 0)
    have eq0 : ∀ u∈interval,H a (curve v u)=0 := by
      intro u hu
      apply (ids _ (sub ⟨u,hu,rfl⟩) _).mpr
      exact good gv sub conn same _ ⟨u,hu,rfl⟩ _ mem
    have zero := curve_annihilates_star (H a) (ne_of_gt hv.1) eq0
    rw [(ids star star_positive a).mp zero]
    exact same _ mem
  have ns : s∉bad := fun h => gs (Or.inr h)
  exact gs (Or.inl ((collapsed s hs ns).symm.trans (collapsed r hr gr)))

end DependentForecast
end
