module

public import SolvedProblems.ProfiniteGraphTags

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Tagged
open Set MFormula
abbrev Node (C : Type*) := C ⊕ (C×ℕ)
variable {C : Type*} (R : C→C→Prop) (tagSize : C→ℕ)

def edge : Node C→Node C→Prop
  | .inl a,.inl b=>R a b
  | .inl a,.inr (b,k)=>a=b ∧ k<tagSize b
  | .inr (b,k),.inl a=>a=b ∧ k<tagSize b
  | .inr _,.inr _=>False

theorem symmetric (r : Symmetric R) : Symmetric (edge R tagSize) := by
  rintro (a|⟨a,i⟩) (b|⟨b,j⟩) h <;> first | exact r h | exact h
theorem loopless (r : ∀c,¬R c c) : ∀x,¬edge R tagSize x x := by
  rintro (a|⟨a,i⟩) <;> first | exact r a | exact id

variable (two : ∀c,2≤tagSize c)
include two
theorem core_not_leaf (c : C) : ¬Leaf (edge R tagSize) (.inl c) := by
  rintro ⟨w,_,only⟩
  have z:=only (.inr (c,0)) (show edge R tagSize _ _ from ⟨rfl,by have := two c;omega⟩)
  have o:=only (.inr (c,1)) (show edge R tagSize _ _ from ⟨rfl,two c⟩)
  exact (by simpa using z.trans o.symm : False)

omit two in
theorem peripheral_leaf (c : C) (k : ℕ) : Leaf (edge R tagSize) (.inr (c,k)) ↔ k<tagSize c := by
  constructor
  · rintro ⟨(d|⟨d,j⟩),h,rest⟩
    · exact h.2
    · exact h.elim
  · intro h
    refine ⟨.inl c,⟨rfl,h⟩,?_⟩
    rintro (d|e) he
    · exact congrArg Sum.inl he.1
    · exact he.elim

def size : Node C→ℕ
  | .inl c=>tagSize c
  | .inr _=>0

def leafIndex (x : Node C) : {y : Node C // edge R tagSize x y ∧ Leaf (edge R tagSize) y} ≃ Fin (size tagSize x) := by
  cases x with
  | inl c =>
    have surj : Function.Surjective (fun i : Fin (tagSize c) =>
        (⟨.inr (c,i.val),⟨rfl,i.isLt⟩,(peripheral_leaf R tagSize c i.val).mpr i.isLt⟩ :
          {y : Node C // edge R tagSize (.inl c) y ∧ Leaf (edge R tagSize) y})) := by
      rintro ⟨(v|⟨v,k⟩),h,l⟩
      · exact (core_not_leaf R tagSize two v l).elim
      · obtain ⟨rfl,lt⟩:=h
        exact ⟨⟨k,lt⟩,rfl⟩
    exact (Equiv.ofBijective _ ⟨fun i j eq=>Fin.ext (congrArg (fun y=>match Subtype.val y with | Sum.inl _=>0 | .inr (_,k)=>k) eq),surj⟩).symm
  | inr q =>
    let A:={y : Node C // edge R tagSize (.inr q) y ∧ Leaf (edge R tagSize) y}
    have emp : IsEmpty A := ⟨by rintro ⟨(v|w),h,l⟩;exact (core_not_leaf R tagSize two v l).elim;exact h.elim⟩
    exact ⟨fun y=>emp.false y |>.elim,Fin.elim0,fun y=>(emp.false y).elim,fun i=>i.elim0⟩

theorem tag_recognition {i j : ℕ} (d : ℕ) (v : Fin i→Node C) (s : Fin j→Set (Node C)) (a : Fin i) :
    (MFormula.tag d a).eval (edge R tagSize) v s ↔ d=size tagSize (v a) := by
  let e:=leafIndex R tagSize two (v a)
  have each (k : ℕ) : (countLeaves k a []).eval (edge R tagSize) v s ↔ k≤size tagSize (v a) := by
    rw [eval_countLeaves,picks_embeddings]
    constructor
    · rintro ⟨f,inj,p⟩
      let q (r : Fin k):=e ⟨f r,(p r).1⟩
      have qi : Function.Injective q := fun l r h=>inj (congrArg Subtype.val (e.injective h))
      simpa using Fintype.card_le_of_injective q qi
    · intro hk
      let f (l : Fin k):=(e.symm (Fin.castLE hk l)).val
      exact ⟨f,(Subtype.val_injective.comp e.symm.injective).comp (Fin.castLE_injective hk),
        fun l=>⟨(e.symm (Fin.castLE hk l)).property,by simp⟩⟩
  change (_ ∧ ¬_) ↔ _
  rw [each,each];omega

end ProfiniteGraph.Tagged
