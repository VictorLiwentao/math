module

public import SolvedProblems.AffineCompactLift
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.WellFoundedSet

@[expose] public section
namespace AffineCompact
variable {A : Type u} [LinearOrder A] {P : A → A → Prop} {S T U : Finset A}

/-- Isomorphism of two finite induced posets together with the independent
auxiliary order. Such a map is unique when it exists, by rigidity of finite chains. -/
structure Relabel (P : A → A → Prop) (S T : Finset A) where
  ord : S ≃o T
  rel : ∀ x y : S, P (ord x).val (ord y).val ↔ P x.val y.val

namespace Relabel

instance : Subsingleton (Relabel P S T) where
  allEq e f := by
    cases e with | mk e he =>
      cases f with | mk f hf =>
        obtain rfl : e = f := Subsingleton.elim _ _
        rfl

def refl (P : A → A → Prop) (S : Finset A) : Relabel P S S :=
  ⟨OrderIso.refl _, fun _ _ => Iff.rfl⟩

def symm (e : Relabel P S T) : Relabel P T S :=
  ⟨e.ord.symm, fun x y => by simpa using (e.rel (e.ord.symm x) (e.ord.symm y)).symm⟩

def trans (e : Relabel P S T) (d : Relabel P T U) : Relabel P S U :=
  ⟨e.ord.trans d.ord, fun x y => (d.rel (e.ord x) (e.ord y)).trans (e.rel x y)⟩

/-- Apply the relabelling to a supported letter; the outside value is immaterial. -/
def onLetters (e : Relabel P S T) (x : A) : A :=
  if h : x ∈ S then (e.ord ⟨x,h⟩).val else x

theorem on_mem (e : Relabel P S T) {x} (h : x ∈ S) : e.onLetters x = (e.ord ⟨x,h⟩).val :=
  dite_eq_left h

theorem inTarget (e : Relabel P S T) {x} (h : x ∈ S) : e.onLetters x ∈ T :=
  e.on_mem h ▸ (e.ord ⟨x,h⟩).property

theorem injOn (e : Relabel P S T) {x y} (hx : x ∈ S) (hy : y ∈ S)
    (eq : e.onLetters x = e.onLetters y) : x = y := by
  rw [e.on_mem hx, e.on_mem hy] at eq
  exact congrArg Subtype.val (e.ord.injective (Subtype.ext eq))

def move (e : Relabel P S T) (w : Word P S) : Word P T where
  letters := w.letters.map e.onLetters
  nodup := by
    apply List.pairwise_map.mpr
    exact w.nodup.imp_of_mem fun hx hy ne eq =>
      ne (e.injOn ((w.support _).mp hx) ((w.support _).mp hy) eq)
  support x := by
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact e.inTarget ((w.support _).mp ha)
    · intro hx
      let a := e.ord.symm ⟨x,hx⟩
      exact List.mem_map.mpr ⟨a.val,(w.support _).mpr a.property,
        (e.on_mem a.property).trans (congrArg Subtype.val (e.ord.apply_symm_apply _))⟩
  respects := by
    apply List.pairwise_map.mpr
    apply w.respects.imp_of_mem
    intro a b ha hb hn hp
    have aa := (w.support _).mp ha
    have bb := (w.support _).mp hb
    rw [e.on_mem aa, e.on_mem bb] at hp
    exact hn ((e.rel ⟨b,bb⟩ ⟨a,aa⟩).mp hp)

theorem move_trans (e : Relabel P S T) (d : Relabel P T U) (w : Word P S) :
    d.move (e.move w) = (e.trans d).move w := by
  apply Word.ext
  change (w.letters.map e.onLetters).map d.onLetters = w.letters.map (e.trans d).onLetters
  rw [List.map_map]
  apply List.map_inj_left.mpr
  intro x hx
  have h := (w.support _).mp hx
  exact (d.on_mem (e.inTarget h)).trans (by simp [on_mem, h, trans])

theorem move_refl (w : Word P S) : (refl P S).move w = w := by
  apply Word.ext
  change w.letters.map (refl P S).onLetters = w.letters
  conv_rhs => rw [← List.map_id w.letters]
  exact List.map_inj_left.mpr (fun a ha => (refl P S).on_mem ((w.support _).mp ha))

def wordEquiv (e : Relabel P S T) : Word P S ≃ Word P T where
  toFun := e.move
  invFun := e.symm.move
  left_inv := fun w => (e.move_trans e.symm w).trans (Subsingleton.elim (e.trans e.symm) (refl P S) ▸ move_refl w)
  right_inv := fun w => (e.symm.move_trans e w).trans (Subsingleton.elim (e.symm.trans e) (refl P T) ▸ move_refl w)

def eraseIso (e : Relabel P S T) (i : S) : (S.erase i.val : Finset A) ≃o T.erase (e.ord i).val := by
  let f := fun x : (S.erase i.val : Finset A) =>
    e.ord ⟨x.val,(Finset.mem_erase.mp x.property).2⟩
  let g := fun y : (T.erase (e.ord i).val : Finset A) =>
    e.ord.symm ⟨y.val,(Finset.mem_erase.mp y.property).2⟩
  refine {
    toFun x := ⟨(f x).val,Finset.mem_erase.mpr ⟨?_,(f x).property⟩⟩
    invFun y := ⟨(g y).val,Finset.mem_erase.mpr ⟨?_,(g y).property⟩⟩
    left_inv x := Subtype.ext (congrArg (fun z : S => z.val) (e.ord.symm_apply_apply ⟨x.val,(Finset.mem_erase.mp x.property).2⟩))
    right_inv y := Subtype.ext (congrArg (fun z : T => z.val) (e.ord.apply_symm_apply ⟨y.val,(Finset.mem_erase.mp y.property).2⟩))
    map_rel_iff' := e.ord.le_iff_le }
  · exact fun h => (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val (e.ord.injective (Subtype.ext h)))
  · intro h
    apply (Finset.mem_erase.mp y.property).1
    exact congrArg Subtype.val ((e.ord.apply_symm_apply _).symm.trans (congrArg e.ord (Subtype.ext h)))

def erase (e : Relabel P S T) (i : S) : Relabel P (S.erase i.val) (T.erase (e.ord i).val) :=
  ⟨e.eraseIso i, fun x y => e.rel ⟨x.val,(Finset.mem_erase.mp x.property).2⟩ ⟨y.val,(Finset.mem_erase.mp y.property).2⟩⟩

theorem move_drop (e : Relabel P S T) (i : S) (w : Word P S) :
    (e.erase i).move (w.drop i.val) = (e.move w).drop (e.ord i).val := by
  apply Word.ext
  change (w.letters.filter (· != i.val)).map (e.erase i).onLetters =
    (w.letters.map e.onLetters).filter (· != (e.ord i).val)
  rw [List.filter_map]
  have hc : w.letters.filter ((· != (e.ord i).val) ∘ e.onLetters) =
      w.letters.filter (· != i.val) := by
    apply List.filter_congr
    intro x hx
    have h := (w.support _).mp hx
    simp only [Function.comp_apply, e.on_mem h]
    by_cases hi : x = i.val
    · subst x
      simp
    · have ne : (e.ord ⟨x,h⟩).val ≠ (e.ord i).val :=
        fun hh => hi (congrArg Subtype.val (e.ord.injective (Subtype.ext hh)))
      change ((e.ord ⟨x,h⟩).val != (e.ord i).val) = (x != i.val)
      exact (bne_iff_ne.mpr ne).trans (bne_iff_ne.mpr hi).symm
  rw [hc]
  apply List.map_inj_left.mpr
  intro x hx
  have h := List.mem_filter.mp hx
  have hs := (w.support x).mp h.1
  have he : x ∈ S.erase i.val := Finset.mem_erase.mpr ⟨by simpa using h.2,hs⟩
  rw [(e.erase i).on_mem he, e.on_mem hs]
  rfl

end Relabel
end AffineCompact
