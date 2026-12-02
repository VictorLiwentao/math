module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section

section
namespace FlatTorusVC
open Set Metric
open scoped InnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Torus {d : ℕ} (L : Submodule ℤ (Space d)) := Space d ⧸ L.toAddSubgroup

variable {d : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]

def project : Space d →+ Torus L := QuotientAddGroup.mk' L.toAddSubgroup

theorem project_zero_iff (v : Space d) : project L v=0 ↔ v∈L :=
  QuotientAddGroup.eq_zero_iff _

theorem nearest_lift (q : Torus L) : ∃ v : Space d,project L v=q ∧ ‖v‖=‖q‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
  have closed : IsClosed (L : Set (Space d)) := AddSubgroup.isClosed_of_isDiscrete L.toAddSubgroup
    (show IsDiscrete (L : Set (Space d)) from DiscreteTopology.isDiscrete)
  obtain ⟨l,hl,eq⟩ := closed.exists_infDist_eq_dist (show (L : Set (Space d)).Nonempty from ⟨0,L.zero_mem⟩) x
  refine ⟨x-l,?_,?_⟩
  · rw [map_sub,(project_zero_iff L l).mpr hl,sub_zero]; rfl
  · rw [QuotientAddGroup.norm_mk]
    exact (dist_eq_norm x l).symm.trans eq.symm

def rep (q : Torus L) : Space d := (nearest_lift L q).choose
theorem project_rep (q : Torus L) : project L (rep L q)=q := (nearest_lift L q).choose_spec.1
theorem norm_rep (q : Torus L) : ‖rep L q‖=‖q‖ := (nearest_lift L q).choose_spec.2

/-- The standard supporting halfspaces of the closed Dirichlet–Voronoi cell. -/
theorem voronoi (q : Torus L) (g : L) : 2*⟪rep L q,(g:Space d)⟫_ℝ≤‖(g:Space d)‖^2 := by
  have H : ‖project L (rep L q-g)‖≤‖rep L q-g‖ := QuotientAddGroup.norm_mk_le_norm
  rw [map_sub,project_rep,(project_zero_iff L g).mpr g.property,sub_zero,←norm_rep L q] at H
  have sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr H
  rw [norm_sub_sq_real] at sq
  linarith

/-- Lattice shifts satisfying the supporting inequalities of three times the Voronoi cell. -/
def Candidate {d : ℕ} (L : Submodule ℤ (Space d)) :=
  {l : L // ∀ g : L,2*⟪(l:Space d),(g:Space d)⟫_ℝ ≤ 3*‖(g:Space d)‖^2}

theorem lift_distance (x c : Torus L) : ∃ l : Candidate L,
    dist (rep L x+(l.val:Space d)) (rep L c)=dist x c := by
  let u := rep L (c-x)
  let a := rep L c-rep L x-u
  have ha : a∈L := by
    apply (project_zero_iff L a).mp
    simp [a,u,map_sub,project_rep]
  let l : L := ⟨a,ha⟩
  have good (g : L) : 2*⟪a,(g:Space d)⟫_ℝ≤3*‖(g:Space d)‖^2 := by
    have A := voronoi L c g
    have B := voronoi L x (-g)
    have C := voronoi L (c-x) (-g)
    simp only [Submodule.coe_neg,inner_neg_right,norm_neg] at B C
    dsimp [a,u]
    simp only [inner_sub_left]
    linarith
  refine ⟨⟨l,good⟩,?_⟩
  rw [dist_eq_norm',dist_eq_norm']
  have e : rep L c-(rep L x+(l:Space d))=u := by dsimp [l,a]; abel
  rw [e,norm_rep]

theorem any_lift (x c : Torus L) (l : L) : dist x c ≤ dist (rep L x+(l:Space d)) (rep L c) := by
  have h : ‖project L (rep L c-(rep L x+l))‖≤‖rep L c-(rep L x+l)‖ :=
    QuotientAddGroup.norm_mk_le_norm
  simpa only [map_sub,map_add,project_rep,(project_zero_iff L l).mpr l.property,add_zero,dist_eq_norm'] using h

end FlatTorusVC
end

section
namespace FlatTorusVC
open Set Module
open scoped InnerProductSpace
variable {d : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

def coordinates : L ≃ₗ[ℤ] (Fin d → ℤ) :=
  (Module.finBasisOfFinrankEq ℤ L ((ZLattice.rank ℝ L).trans finrank_euclideanSpace_fin)).equivFun

def residue (a : Candidate L) (i : Fin d) : ZMod 4 := (coordinates L a.val i : ℤ)

/-- Two allowable lifts in the same residue class modulo 4 coincide. -/
theorem residue_injective : Function.Injective (residue L) := by
  intro a b h
  have mult (i : Fin d) : (4 : ℤ) ∣ (coordinates L a.val i-coordinates L b.val i) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mp (congrFun h.symm i)
  choose c hc using mult
  let g := (coordinates L).symm c
  have ge : (4:ℤ) • g=a.val-b.val := by
    apply (coordinates L).injective
    ext i
    simp only [map_smul,map_sub,Pi.sub_apply,Pi.smul_apply,g,LinearEquiv.apply_symm_apply,
      smul_eq_mul]
    exact (hc i).symm
  have eg : (a.val:Space d)-(b.val:Space d)=(4:ℝ) • (g:Space d) := by
    have v := congrArg (fun x : L => (x:Space d)) ge.symm
    simpa only [Submodule.coe_sub,Submodule.coe_smul,←Int.cast_smul_eq_zsmul ℝ,Int.cast_ofNat] using v
  have A := a.property g
  have B := b.property (-g)
  simp only [Submodule.coe_neg,inner_neg_right,norm_neg] at B
  have bound : 2*⟪(a.val:Space d)-(b.val:Space d),(g:Space d)⟫_ℝ≤6*‖(g:Space d)‖^2 := by
    rw [inner_sub_left]; linarith
  rw [eg,real_inner_smul_left,real_inner_self_eq_norm_sq] at bound
  have normZero : ‖(g:Space d)‖=0 := by nlinarith [sq_nonneg ‖(g:Space d)‖]
  have gz : (g:Space d)=0 := norm_eq_zero.mp normZero
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp (by simpa [gz] using eg)))

instance candidateFinite : Finite (Candidate L) := Finite.of_injective (residue L) (residue_injective L)

instance candidateFintype : Fintype (Candidate L) := Fintype.ofFinite _

theorem candidate_card : Fintype.card (Candidate L)≤4^d := by
  have h := Fintype.card_le_of_injective _ (residue_injective L)
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using h

end FlatTorusVC
end

section
namespace FlatTorusVC.Euclidean
open Set Finset Module Metric
open scoped InnerProductSpace

def metricBall {E : Type*} [MetricSpace E] (closed : Bool) (c : E) (r : ℝ) : Set E :=
  if closed then closedBall c r else ball c r

def BallShatters {E : Type*} [MetricSpace E] {n : ℕ} (closed : Bool) (x : Fin n→E) :=
  ∀ A : Set (Fin n),∃ c : E,∃ r : ℝ,∀ i,x i∈metricBall closed c r ↔ i∈A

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

end Inner
end FlatTorusVC.Euclidean
end

section
namespace FlatTorusVC
open Finset
open scoped Classical
variable {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

def signature (p : J→Space d) (closed : Bool) (c : Space d) (r : ℝ) : Finset J :=
  univ.filter (fun j => p j∈FlatTorusVC.Euclidean.metricBall closed c r)

def family (p : J→Space d) (closed : Bool) := univ.filter
  (fun T : Finset J => ∃ c r,signature p closed c r=T)

theorem finite_trace_dimension (p : J→Space d) (closed : Bool) : (family p closed).vcDim≤d+1 := by
  apply Finset.sup_le
  intro s hs
  have sh := Finset.mem_shatterer.mp hs
  let e := s.equivFinOfCardEq (show s.card=s.card from rfl)
  let f := fun i : Fin s.card => (e.symm i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have lift : FlatTorusVC.Euclidean.BallShatters closed (p ∘ f) := by
    intro A
    let selected := (univ.filter (fun i : Fin s.card => i∈A)).image f
    have sub : selected⊆s := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (e.symm i).property
    obtain ⟨T,hT,eq⟩ := sh sub
    obtain ⟨c,r,rfl⟩ := (mem_filter.mp hT).2
    refine ⟨c,r,fun i => ?_⟩
    have mem : f i∈selected ↔ i∈A := by simp [selected,mem_image,inj.eq_iff]
    rw [←mem,←eq,mem_inter]
    exact ⟨fun h => ⟨(e.symm i).property,mem_filter.mpr ⟨mem_univ _,h⟩⟩,
      fun h => (mem_filter.mp h.2).2⟩
  have dim : Module.finrank ℝ (Space d)=d := finrank_euclideanSpace_fin
  exact (FlatTorusVC.Euclidean.euclidean_upper lift).trans_eq (congrArg (·+1) dim)

theorem trace_bound (p : J→Space d) (closed : Bool) {N : ℕ} (hN : Fintype.card J≤N) (pos : 0<N) :
    (family p closed).card ≤ (d+2)*N^(d+1) := by
  let F := family p closed
  have vc := finite_trace_dimension p closed
  calc
    F.card ≤ F.shatterer.card := card_le_card_shatterer _
    _ ≤ ∑ i∈Iic F.vcDim, (Fintype.card J).choose i := card_shatterer_le_sum_vcDim
    _ ≤ ∑ _∈Iic F.vcDim,N^(d+1) := by
      apply sum_le_sum
      intro i hi
      exact ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hN i)).trans
        (Nat.pow_le_pow_right pos ((mem_Iic.mp hi).trans vc))
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.card_Iic]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ vc)

theorem projected_trace_count {m : ℕ} (p : Fin m × J → Space d) (closed : Bool)
    (h : ∀ A : Finset (Fin m),∃ c r,∀ i,(∃ j,p (i,j)∈FlatTorusVC.Euclidean.metricBall closed c r) ↔ i∈A) :
    2^m≤(family p closed).card := by
  let F := family p closed
  have sub : (univ : Finset (Finset (Fin m)))⊆F.image (fun s => s.image Prod.fst) := by
    intro A _
    obtain ⟨c,r,H⟩ := h A
    refine mem_image.mpr ⟨signature p closed c r,mem_filter.mpr ⟨mem_univ _,c,r,rfl⟩,?_⟩
    ext i
    rw [←H,mem_image]
    constructor
    · rintro ⟨⟨j,l⟩,hj,rfl⟩
      exact ⟨l,(mem_filter.mp hj).2⟩
    · rintro ⟨l,hl⟩
      exact ⟨(i,l),mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩
  simpa [F] using (card_le_card sub).trans (card_image_le (f:=fun s : Finset (Fin m × J) => s.image Prod.fst))

theorem numerical_bound (d : ℕ) :
    (d+2)*(16*(d+1)^2*4^d)^(d+1)<2^(16*(d+1)^2) := by
  have a : d+1≤2^d := Nat.succ_le_of_lt d.lt_two_pow_self
  have b : d+2≤2^(d+1) := Nat.succ_le_of_lt (d+1).lt_two_pow_self
  have n : 16*(d+1)^2*4^d ≤ 2^(4+4*d) := by
    calc
      _ ≤ 16*(2^d)^2*4^d := by gcongr
      _ = _ := by
        rw [show (16:ℕ)=2^4 by decide,show (4:ℕ)^d=(2^2)^d by norm_num,←pow_mul,←pow_mul,
          ←pow_add,←pow_add]
        congr 1
        omega
  calc
    _ ≤ 2^(d+1)*(2^(4+4*d))^(d+1) := Nat.mul_le_mul b (Nat.pow_le_pow_left n _)
    _ = 2^((d+1)+(4+4*d)*(d+1)) := by rw [←pow_mul,←pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith [Nat.zero_le (d^2)])

end FlatTorusVC
end

section
namespace FlatTorusVC
open Set
variable {d : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Membership in either kind of quotient-metric ball is the union of genuine Euclidean ball traces. -/
theorem lift_membership (closed : Bool) (x c : Torus L) (r : ℝ) :
    x∈FlatTorusVC.Euclidean.metricBall closed c r ↔ ∃ j : Candidate L,
      rep L x+(j.val:Space d)∈FlatTorusVC.Euclidean.metricBall closed (rep L c) r := by
  obtain ⟨l,eq⟩ := lift_distance L x c
  cases closed
  · change dist x c<r ↔ ∃ j : Candidate L,dist (rep L x+(j.val:Space d)) (rep L c)<r
    exact ⟨fun h => ⟨l,eq.trans_lt h⟩,fun ⟨j,h⟩ => (any_lift L x c j.val).trans_lt h⟩
  · change dist x c≤r ↔ ∃ j : Candidate L,dist (rep L x+(j.val:Space d)) (rep L c)≤r
    exact ⟨fun h => ⟨l,eq.trans_le h⟩,fun ⟨j,h⟩ => (any_lift L x c j.val).trans h⟩

theorem shatter_count {m : ℕ} {p : Fin m→Torus L} (closed : Bool)
    (hm : 0<m) (h : FlatTorusVC.Euclidean.BallShatters closed p) :
    2^m≤(d+2)*(m*4^d)^(d+1) := by
  classical
  let samples (ij : Fin m × Candidate L) := rep L (p ij.1)+(ij.2.val:Space d)
  have H (A : Finset (Fin m)) : ∃ c r,∀ i,(∃ j,samples (i,j)∈FlatTorusVC.Euclidean.metricBall closed c r) ↔ i∈A := by
    obtain ⟨c,r,hc⟩ := h (A : Set (Fin m))
    exact ⟨rep L c,r,fun i => ((lift_membership L closed (p i) c r).symm).trans (hc i)⟩
  have card : Fintype.card (Fin m × Candidate L)≤m*4^d := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (candidate_card L)
  exact (projected_trace_count samples closed H).trans (trace_bound samples closed card (by positivity))

/-- The flat torus of an arbitrary full-rank Euclidean lattice, for both open and closed metric balls. -/
theorem flat_torus_ball_bound {m : ℕ} {p : Fin m→Torus L} (closed : Bool)
    (h : FlatTorusVC.Euclidean.BallShatters closed p) : m≤16*(d+1)^2 := by
  classical
  by_contra! large
  let N := 16*(d+1)^2
  let f : Fin N ↪ Fin m := Fin.castLEEmb large.le
  have small : FlatTorusVC.Euclidean.BallShatters closed (p ∘ f) := by
    intro A
    obtain ⟨c,r,hc⟩ := h (f '' A)
    exact ⟨c,r,fun i => (hc (f i)).trans (f.injective.mem_set_image)⟩
  exact (not_lt_of_ge (shatter_count L closed (m:=N) (by dsimp [N]; positivity) small)) (numerical_bound d)

/-- Fixing any radius restricts the range family and preserves the bound. -/
theorem fixed_radius_bound {m : ℕ} {p : Fin m→Torus L} (closed : Bool) (r : ℝ)
    (h : ∀ A : Set (Fin m),∃ c,∀ i,p i∈FlatTorusVC.Euclidean.metricBall closed c r ↔ i∈A) :
    m≤16*(d+1)^2 := by
  apply flat_torus_ball_bound L closed (p:=p)
  intro A
  obtain ⟨c,hc⟩ := h A
  exact ⟨c,r,hc⟩

end FlatTorusVC
end
