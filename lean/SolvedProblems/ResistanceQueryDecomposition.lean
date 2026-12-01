module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ResistanceSwitch
open Finset SimpleGraph
/-- A standard tree decomposition of width at most three. The bags containing
a fixed vertex are nonempty and induce a connected subtree. -/
def WidthThree {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (tree : SimpleGraph T) (B : T→Finset V),
    tree.IsTree ∧ (∀t,(B t).card≤4) ∧ (∀a b,G.Adj a b→∃t,a∈B t ∧ b∈B t) ∧
    ∀v,(tree.induce {t|v∈B t}).Connected

variable {I : Type} [Fintype I] [DecidableEq I]
def up (p : I→I) (i : I) : Option I := if p i=i then none else some (p i)
def branches (p : I→I) : SimpleGraph (Option I) where
  Adj x y := (∃i,x=some i ∧ y=up p i) ∨ (∃i,y=some i ∧ x=up p i)
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by
    rintro x (⟨i,rfl,e⟩|⟨i,rfl,e⟩) <;> simp [up] at e <;> exact e.1 e.2.symm⟩

theorem branch_step (p : I→I) (i : I) : (branches p).Adj (some i) (up p i) := Or.inl ⟨i,rfl,rfl⟩

theorem branch_tree {p : I→I} (idem : ∀i,p (p i)=p i) : (branches p).IsTree := by
  have reach (x : Option I) : (branches p).Reachable x none := by
    cases x with
    | none=>exact .refl _
    | some i=>
      by_cases e:p i=i
      · simpa [up,e] using (branch_step p i).reachable
      · have f:=branch_step p (p i)
        rw [up,if_pos (idem i)] at f
        exact (show (branches p).Adj (some i) (some (p i)) by simpa [up,e] using branch_step p i).reachable.trans f.reachable
  have connected : (branches p).Connected:=⟨fun i j=>(reach i).trans (reach j).symm⟩
  let edge (i : I) : (branches p).edgeSet:=⟨s(some i,up p i),branch_step p i⟩
  have injective : Function.Injective edge := by
    intro i j h
    have same : s(some i,up p i)=s(some j,up p j):=congrArg Subtype.val h
    rw [Sym2.eq_iff] at same
    rcases same with ⟨eq,_⟩|⟨l,r⟩
    · exact Option.some.inj eq
    · by_cases ei:p i=i
      · simp [up,ei] at r
      · by_cases ej:p j=j
        · simp [up,ej] at l
        · simp [up,ei,ej] at l r
          have eq:p i=i := calc
            p i = p (p j) := congrArg p l
            _ = p j := idem j
            _ = i := l.symm
          exact (ei eq).elim
  have surj : Function.Surjective edge := by
    rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with | _ x y =>
      change (branches p).Adj x y at hz
      rcases hz with (⟨i,hx,hy⟩|⟨i,hy,hx⟩)
      · exact ⟨i,Subtype.ext (by simp [edge,hx,hy])⟩
      · exact ⟨i,Subtype.ext (by simp [edge,hx,hy,Sym2.eq_swap])⟩
  rw [isTree_iff_connected_and_card];refine ⟨connected,?_⟩
  rw [←Nat.card_congr (Equiv.ofBijective edge ⟨injective,surj⟩)]
  simp [Nat.card_eq_fintype_card]
end ResistanceSwitch
