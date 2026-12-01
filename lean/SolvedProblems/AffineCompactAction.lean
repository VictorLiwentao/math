module

public import SolvedProblems.AffineCompactInvariant
public import Mathlib.Algebra.Group.Action.Pi

@[expose] public section
namespace AffineCompact
variable {A : Type u} [LinearOrder A] {P : A → A → Prop}

namespace Aut

@[ext] theorem ext {g h : Aut P} (eq : ∀ a, g.ord a = h.ord a) : g = h := by
  cases g
  cases h
  congr
  exact OrderIso.ext (funext eq)

instance : Group (Aut P) where
  mul g h := ⟨h.ord.trans g.ord, fun a b => (g.rel _ _).trans (h.rel a b)⟩
  one := ⟨OrderIso.refl _,fun _ _ => Iff.rfl⟩
  inv g := ⟨g.ord.symm,fun a b => by simpa using (g.rel (g.ord.symm a) (g.ord.symm b)).symm⟩
  mul_assoc _ _ _ := ext (fun _ => rfl)
  one_mul _ := ext (fun _ => rfl)
  mul_one _ := ext (fun _ => rfl)
  inv_mul_cancel g := ext (fun a => g.ord.symm_apply_apply a)

@[simp] theorem mul_ord (g h : Aut P) (a : A) : (g*h).ord a = g.ord (h.ord a) := rfl
@[simp] theorem inv_ord (g : Aut P) (a : A) : (g⁻¹).ord a = g.ord.symm a := rfl
@[simp] theorem one_ord (a : A) : (1 : Aut P).ord a = a := rfl

theorem image_mul (g h : Aut P) (S : Finset A) : (g*h).image S = g.image (h.image S) := by
  ext y
  simp only [image,Finset.mem_map_equiv]
  rfl

theorem pull_at {g : Aut P} {x y : Extension P} {S : Finset A}
    (h : x.val (g.image S) = y.val (g.image S)) : (g.pull x).val S = (g.pull y).val S :=
  congrArg (g.localIso S).symm.move h

theorem pull_word (g : Aut P) (x : Extension P) (S : Finset A) :
    ((g.pull x).val S).letters = (x.val (g.image S)).letters.map g.ord.symm := g.pull_letters _ _

@[simp] theorem pull_one (x : Extension P) : (1 : Aut P).pull x = x := by
  apply Subtype.ext
  funext S
  apply Word.ext
  rw [pull_word]
  change (x.val ((1 : Aut P).image S)).letters.map id = (x.val S).letters
  rw [List.map_id]
  exact congrArg (fun T => (x.val T).letters) (show (1 : Aut P).image S = S by ext a; simp only [image,Finset.mem_map_equiv]; rfl)

theorem pull_mul (g h : Aut P) (x : Extension P) : (g*h).pull x = h.pull (g.pull x) := by
  apply Subtype.ext
  funext S
  apply Word.ext
  rw [pull_word,pull_word,pull_word,List.map_map]
  rw [show (x.val ((g*h).image S)).letters = (x.val (g.image (h.image S))).letters from
    congrArg (fun T => (x.val T).letters) (image_mul g h S)]
  rfl

end Aut

/-- Richness of the orbit and ultrahomogeneity of the expanded poset. The
latter extends every finite isomorphism preserving the distinguished extension. -/
structure HomogeneousExpansion (L : Extension P) : Prop where
  orbit (S : Finset A) (w : Word P S) : ∃ g : Aut P, (g.pull L).val S = w
  extend {S T : Finset A} (e : Relabel P S T) (h : e.move (L.val S) = L.val T) :
    ∃ k : Aut P, k.pull L = L ∧ ∀ a : S, k.ord a.val = (e.ord a).val

/-- Two orbit orders agreeing on a finite subposet differ, on its copy, by
an automorphism of the distinguished expansion. -/
theorem HomogeneousExpansion.align {L : Extension P} (M : HomogeneousExpansion L)
    (g h : Aut P) (S : Finset A) (agree : (g.pull L).val S = (h.pull L).val S) :
    ∃ k : Aut P, k.pull L = L ∧ ∀ a ∈ S, k.ord (g.ord a) = h.ord a := by
  let e := g.localIso S
  let d := h.localIso S
  let t := e.symm.trans d
  have ab : e.symm.move (L.val (g.image S)) = d.symm.move (L.val (h.image S)) := agree
  have compatible : t.move (L.val (g.image S)) = L.val (h.image S) := by
    rw [← Relabel.move_trans,ab]
    exact d.wordEquiv.right_inv _
  obtain ⟨k,fix,hk⟩ := M.extend t compatible
  refine ⟨k,fix,fun a ha => ?_⟩
  have eq := hk (e.ord ⟨a,ha⟩)
  change k.ord (g.ord a) = (d.ord (e.ord.symm (e.ord ⟨a,ha⟩))).val at eq
  rw [e.ord.symm_apply_apply] at eq
  exact eq

end AffineCompact
