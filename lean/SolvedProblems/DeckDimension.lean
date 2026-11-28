module

public import SolvedProblems.DeckKernel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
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
