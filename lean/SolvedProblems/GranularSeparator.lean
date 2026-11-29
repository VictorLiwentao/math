module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation

@[expose] public section

namespace GranularTopology
open Finset
open Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices reachable in the synchronous graph after deleting the faulty set. -/
def reached (S : V → V → Prop) (F A : Finset V) : Finset V :=
  univ.filter (fun v => v ∉ F ∧ ∃ a ∈ A,
    Relation.ReflTransGen (fun u w => u ∉ F ∧ w ∉ F ∧ S u w) a v)

def Fails (S : V → V → Prop) (h f : ℕ) : Prop :=
  ∃ F A : Finset V, F.card = f ∧ A.card = h ∧ Disjoint F A ∧
    (reached S F A).card ≤ f

def Shores (S : V → V → Prop) (h f : ℕ) : Prop :=
  ∃ X Y : Finset V, Disjoint X Y ∧ h ≤ X.card ∧ h ≤ Y.card ∧
    X.card+Y.card = h+f ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ S x y

theorem separator (S : V → V → Prop) (h f : ℕ) (count : Fintype.card V = h+2*f) :
    Fails S h f ↔ Shores S h f := by
  classical
  constructor
  · rintro ⟨F,A,fc,ac,dis,small⟩
    let X := reached S F A
    let Y := (F ∪ X)ᶜ
    have memX (x : V) : x ∈ X ↔ x ∉ F ∧ ∃ a ∈ A,
        Relation.ReflTransGen (fun u w => u ∉ F ∧ w ∉ F ∧ S u w) a x := by simp [X,reached]
    have fdis : Disjoint F X := Finset.disjoint_left.mpr fun x hx xmem => (memX x).1 xmem |>.1 hx
    have included : A ⊆ X := fun x hx => (memX x).2
      ⟨fun xf => Finset.disjoint_left.mp dis xf hx,x,hx,.refl⟩
    have cx : h ≤ X.card := ac ▸ Finset.card_le_card included
    have cy : Y.card = Fintype.card V - (f+X.card) := by
      simp only [Y,Finset.card_compl,Finset.card_union_of_disjoint fdis,fc]
    change X.card ≤ f at small
    refine ⟨X,Y,?_,cx,by omega,by omega,?_⟩
    · exact Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_compl.mp hy) (mem_union_right _ hx))
    · intro x hx y hy xy
      obtain ⟨xf,a,ha,path⟩ := (memX x).1 hx
      have outside := Finset.mem_compl.mp hy
      have yf : y ∉ F := fun mem => outside (mem_union_left _ mem)
      exact outside (mem_union_right _ ((memX y).2 ⟨yf,a,ha,path.tail ⟨xf,yf,xy⟩⟩))
  · rintro ⟨X,Y,dis,cx,cy,amount,noedge⟩
    let F := (X ∪ Y)ᶜ
    obtain ⟨A,ax,ac⟩ := Finset.exists_subset_card_eq cx
    have inside : reached S F A ⊆ X := by
      intro v hv
      obtain ⟨_,a,ha,path⟩ := (mem_filter.mp hv).2
      have stay {w : V} (steps : Relation.ReflTransGen (fun u z => u ∉ F ∧ z ∉ F ∧ S u z) a w) :
          w ∈ X := by
        induction steps with
        | refl => exact ax ha
        | @tail u t _ edge ih =>
          have together : t ∈ X ∪ Y := by
            by_contra hw
            exact edge.2.1 (Finset.mem_compl.mpr hw)
          exact (mem_union.mp together).resolve_right (fun wy => noedge u ih t wy edge.2.2)
      exact stay path
    refine ⟨F,A,?_,ac,?_,(Finset.card_le_card inside).trans (by omega)⟩
    · simp only [F,Finset.card_compl,Finset.card_union_of_disjoint dis,amount,count]
      omega
    · exact Finset.disjoint_left.mpr (fun a hf ha => (Finset.mem_compl.mp hf) (mem_union_left _ (ax ha)))

end
end GranularTopology
