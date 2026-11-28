module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

section

namespace DeckKernel
open Finset
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Entry in card j at vertex x, counting the surviving neighbors of x. -/
def cardEntry (x j : V) : ℝ := if x=j then 0 else ((G.neighborFinset x).erase j).card

def test (f : V → ℝ) (j : V) := ∑ x, cardEntry G x j*f x
def weight (f : V → ℝ) := ∑ x, (G.degree x:ℝ)*f x
def signless (f : V → ℝ) (j : V) :=
  (G.degree j:ℝ)*f j + ∑ x ∈ G.neighborFinset j, f x

theorem entry_formula (x j : V) : cardEntry G x j =
    (G.degree x:ℝ) - (if x=j then (G.degree x:ℝ) else 0) - (if G.Adj j x then 1 else 0) := by
  by_cases e : x=j
  · subst x
    simp [cardEntry]
  · by_cases edge : G.Adj j x
    · have mem : j ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr edge.symm
      have hc := Finset.card_erase_add_one mem
      have cast : ((((G.neighborFinset x).erase j).card:ℕ):ℝ)+1 = (G.degree x:ℝ) := by
        exact_mod_cast hc
      simp [cardEntry,e,edge]
      linarith
    · have mem : j ∉ G.neighborFinset x := fun h => edge ((G.mem_neighborFinset _ _).mp h).symm
      simp [cardEntry,e,edge,Finset.erase_eq_of_notMem mem]

theorem transpose_formula (f : V → ℝ) (j : V) : test G f j = weight G f - signless G f j := by
  classical
  have ns : G.neighborFinset j = univ.filter (G.Adj j) := by ext; simp
  simp only [test,entry_formula,sub_mul,sum_sub_distrib,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,weight,signless,ns,Finset.sum_filter]
  ring

omit [DecidableEq V] in
theorem sum_neighbors (f : V → ℝ) : (∑ j, ∑ x ∈ G.neighborFinset j, f x) = weight G f := by
  classical
  have ns (j : V) : G.neighborFinset j = univ.filter (G.Adj j) := by ext; simp
  simp only [ns,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ j, if G.Adj j x then f x else 0) = _
  simp_rw [show ∀ j, G.Adj j x ↔ G.Adj x j from fun j => G.adj_comm j x]
  rw [← Finset.sum_filter,← ns]
  simp

omit [DecidableEq V] in
theorem sum_signless (f : V → ℝ) : ∑ j, signless G f j = 2*weight G f := by
  simp only [signless,Finset.sum_add_distrib,sum_neighbors,weight]
  ring

theorem kernel_signless (hn : 2 < Fintype.card V) (f : V → ℝ) :
    (∀ j, test G f j = 0) ↔ ∀ j, signless G f j = 0 := by
  have nn : (2:ℝ) < Fintype.card V := by exact_mod_cast hn
  constructor
  · intro h
    have hz (j) : signless G f j = weight G f := by have := h j; rw [transpose_formula] at this; linarith
    have sums := sum_signless G f
    simp only [hz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sums
    have prod : ((Fintype.card V:ℝ)-2)*weight G f = 0 := by linarith
    have eq := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr nn.ne')
    exact fun j => (hz j).trans eq
  · intro h j
    have sums := sum_signless G f
    simp only [h,Finset.sum_const_zero] at sums
    rw [transpose_formula,h,sub_zero]
    linarith

omit [DecidableEq V] in
theorem expand_degree (f : V → ℝ) (j : V) : (G.degree j:ℝ)*f j = ∑ _ ∈ G.neighborFinset j, f j := by
  simp

omit [DecidableEq V] in
theorem edge_kernel (f : V → ℝ) : (∀ j, signless G f j = 0) ↔
    ∀ ⦃x y⦄, G.Adj x y → f x = -f y := by
  classical
  have expand (j) : signless G f j = ∑ x ∈ G.neighborFinset j, (f j+f x) := by
    simp only [signless,expand_degree,Finset.sum_add_distrib]
  constructor
  · intro h
    have zero : ∑ j, ∑ x ∈ G.neighborFinset j, (f j+f x)^2 = 0 := by
      have localEq (j) : ∑ x ∈ G.neighborFinset j, (f j+f x)^2 =
          2*f j*signless G f j - (G.degree j:ℝ)*(f j)^2 +
          ∑ x ∈ G.neighborFinset j, (f x)^2 := by
        rw [expand,expand_degree G (fun i => (f i)^2),Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      simp only [localEq,h,mul_zero,zero_sub,sum_add_distrib,sum_neg_distrib,sum_neighbors,weight]
      ring
    intro x y e
    have row := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp zero x (mem_univ _)
    have cell := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp row y ((G.mem_neighborFinset _ _).mpr e)
    linarith [sq_eq_zero_iff.mp cell]
  · intro h j
    rw [expand]
    apply sum_eq_zero
    intro i hi
    rw [h ((G.mem_neighborFinset _ _).mp hi),neg_add_cancel]

end
end DeckKernel

end

section

namespace DeckKernel
noncomputable section
open Classical SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

def Bip (C : G.ConnectedComponent) := Nonempty (C.toSimpleGraph.Coloring Bool)

def signs (b : Bool) : ℝ := if b then 1 else -1

theorem signs_opp {b t : Bool} (h : b ≠ t) : signs b = -signs t := by
  cases b <;> cases t <;> simp_all [signs]

theorem signs_sq (b : Bool) : signs b * signs b = 1 := by cases b <;> norm_num [signs]

def altSpace : Submodule ℝ (V → ℝ) where
  carrier := {f | ∀ ⦃x y⦄, G.Adj x y → f x = -f y}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x y e; change f x + g x = -(f y+g y); rw [hf e,hg e]; ring
  smul_mem' := by intro r f hf x y e; change r * f x = -(r * f y); rw [hf e]; ring

theorem alt_rule (f : altSpace G) {x y} (h : G.Adj x y) : f.val x = -f.val y := f.property h

theorem const_walk {W A : Type*} {H : SimpleGraph W} (a : W → A)
    (adj : ∀ ⦃v w⦄, H.Adj v w → a v = a w) {v w : W} (p : H.Walk v w) : a v = a w := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (adj h).trans ih

theorem vanishes (f : altSpace G) (C : G.ConnectedComponent) (nonbip : ¬Bip G C)
    (x : C) : f.val x.val = 0 := by
  by_contra ne
  apply nonbip
  have nz (y : C) : f.val y.val ≠ 0 := by
    have e := const_walk (H := C.toSimpleGraph) (fun v : C => (f.val v.val)^2)
      (fun {u v} h => by rw [alt_rule G f (x := u.val) (y := v.val) h,neg_sq]) (C.connected_toSimpleGraph.preconnected x y).some
    intro hy
    rw [hy,zero_pow (by decide : 2 ≠ 0)] at e
    exact ne (sq_eq_zero_iff.mp e)
  refine ⟨SimpleGraph.Coloring.mk (fun v : C => decide (0 < f.val v.val)) (fun {v w} e => ?_)⟩
  have opp : f.val v.val = -f.val w.val := alt_rule G f e
  rcases lt_or_gt_of_ne (nz w) with neg | pos
  · simp [neg.not_gt,show 0 < f.val v.val by linarith]
  · simp [pos,show ¬0 < f.val v.val by linarith]

abbrev BipComp := {C : G.ConnectedComponent // Bip G C}

def root (C : G.ConnectedComponent) : C := ⟨C.out,C.out_eq⟩

def sgn (C : BipComp G) (v : C.val) : ℝ := signs (C.property.some v)

theorem sign_edge (C : BipComp G) {x y : C.val} (e : C.val.toSimpleGraph.Adj x y) :
    sgn G C x = -sgn G C y := signs_opp (C.property.some.valid e)

def coordinates : altSpace G →ₗ[ℝ] (BipComp G → ℝ) where
  toFun f C := sgn G C (root G C.val) * f.val C.val.out
  map_add' f g := by ext; exact mul_add .. 
  map_smul' a f := by ext; change _ * (a * _) = a * (_ * _); ring

theorem coordinates_read (f : altSpace G) (C : BipComp G) (v : C.val) :
    sgn G C v * coordinates G f C = f.val v.val := by
  have e := const_walk (H := C.val.toSimpleGraph) (fun x : C.val => sgn G C x * f.val x.val)
    (fun {x y} h => by rw [sign_edge G C h,alt_rule G f (x := x.val) (y := y.val) h,neg_mul_neg]) (C.val.connected_toSimpleGraph.preconnected (root G C.val) v).some
  change sgn G C v * (sgn G C (root G C.val) * f.val C.val.out) = _
  change sgn G C (root G C.val) * f.val C.val.out = _ at e
  rw [e,← mul_assoc,show sgn G C v * sgn G C v = 1 from signs_sq _,one_mul]

def reconstruct (a : BipComp G → ℝ) (v : V) : ℝ :=
  if h : Bip G (G.connectedComponentMk v) then sgn G ⟨_,h⟩ ⟨v,rfl⟩ * a ⟨_,h⟩ else 0

theorem reconstruct_on (a : BipComp G → ℝ) {C : G.ConnectedComponent} (v : C) :
    reconstruct G a v.val = if h : Bip G C then sgn G ⟨C,h⟩ v * a ⟨C,h⟩ else 0 := by
  rcases v with ⟨v,hv⟩
  change G.connectedComponentMk v = C at hv
  subst C
  rfl

theorem coordinates_bijective : Function.Bijective (coordinates G) := by
  constructor
  · intro f g e
    apply Subtype.ext
    funext v
    let C := G.connectedComponentMk v
    let w : C := ⟨v,rfl⟩
    by_cases h : Bip G C
    · exact (coordinates_read G f ⟨C,h⟩ w).symm.trans (by rw [e]; exact coordinates_read G g _ _)
    · exact (vanishes G f C h w).trans (vanishes G g C h w).symm
  · intro a
    have ok : reconstruct G a ∈ altSpace G := by
      intro x y e
      let C := G.connectedComponentMk y
      let u : C := ⟨x,ConnectedComponent.connectedComponentMk_eq_of_adj e⟩
      let v : C := ⟨y,rfl⟩
      change reconstruct G a u.val = -reconstruct G a v.val
      rw [reconstruct_on,reconstruct_on]
      by_cases h : Bip G C
      · simp only [h,dite_true]
        rw [sign_edge G (⟨C,h⟩ : BipComp G) (show C.toSimpleGraph.Adj u v from e),neg_mul]
      · simp [h]
    refine ⟨⟨_,ok⟩,funext fun C => ?_⟩
    change sgn G C (root G C.val) * reconstruct G a (root G C.val).val = _
    rw [reconstruct_on,dite_eq_left C.property,← mul_assoc]
    change signs _ * signs _ * _ = _
    rw [signs_sq,one_mul]

end
end DeckKernel

end

section

namespace DeckKernel
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Evaluation against the degree vector of the card with vertex `j` deleted. -/
def cardForm (j : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ x, cardEntry G x j • (LinearMap.proj x : (V → ℝ) →ₗ[ℝ] ℝ)

/-- Common orthogonal complement of every degree-weighted deleted card. -/
def cardSpace : Submodule ℝ (V → ℝ) := ⨅ j, (cardForm G j).ker

theorem cardSpace_eq (hn : 2 < Fintype.card V) : cardSpace G = altSpace G := by
  apply SetLike.ext
  intro f
  calc
    f ∈ cardSpace G ↔ ∀ j, test G f j = 0 := by
      simp only [cardSpace, Submodule.mem_iInf, LinearMap.mem_ker, cardForm,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, test]
    _ ↔ f ∈ altSpace G := (kernel_signless G hn f).trans (edge_kernel G f)

/-- Each bipartite connected component contributes exactly one free real
mode, including isolated vertices. All other components contribute zero. -/
theorem dimension (hn : 2 < Fintype.card V) :
    Module.finrank ℝ (cardSpace G) = Nat.card (BipComp G) := by
  classical
  rw [cardSpace_eq G hn]
  let eq := LinearEquiv.ofBijective (coordinates G) (coordinates_bijective G)
  let _ := Fintype.ofFinite (BipComp G)
  rw [eq.finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]

/-- A graph with no bipartite component has no unit vector satisfying
all the full-deck constraints. -/
theorem no_unit (hn : 2 < Fintype.card V) (nb : ∀ C, ¬Bip G C) :
    ¬ ∃ f : V → ℝ, (∀ j, test G f j = 0) ∧ ∑ j, (f j)^2 = 1 := by
  rintro ⟨f,h,unit⟩
  have alt : f ∈ altSpace G := (edge_kernel G f).mp ((kernel_signless G hn f).mp h)
  have zero (v : V) : f v = 0 :=
    vanishes G ⟨f,alt⟩ (G.connectedComponentMk v) (nb _) ⟨v,rfl⟩
  simp [zero] at unit

end
end DeckKernel

end
