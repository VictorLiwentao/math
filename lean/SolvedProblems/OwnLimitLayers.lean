module

public import SolvedProblems.OwnLimitCantor
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section

namespace OwnLimit
open Set

variable {X : Type*}

/-- Finitely or countably branching reachability, including the starting point. -/
def stepSet (succ : X → Set X) (x : X) : ℕ → Set X :=
  Nat.rec {x} (fun _ t => ⋃ y ∈ t, succ y)

def reach (succ : X → Set X) (x : X) : Set X := ⋃ n, stepSet succ x n

theorem reach_self (succ : X → Set X) (x : X) : x ∈ reach succ x :=
  mem_iUnion.mpr ⟨0,mem_singleton x⟩

theorem reach_step {succ : X → Set X} {a x y : X} (hx : x ∈ reach succ a) (hy : y ∈ succ x) :
    y ∈ reach succ a := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n+1,mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hn,hy⟩⟩⟩

theorem reach_countable {succ : X → Set X} (hs : ∀ x, (succ x).Countable) (a : X) :
    (reach succ a).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => exact countable_singleton a
  | succ n ih => exact ih.biUnion (fun y _ => hs y)

noncomputable def serial (x : X) : Ordinal := Ordinal.typein WellOrderingRel x

theorem serial_injective : Function.Injective (serial (X := X)) :=
  Ordinal.typein_injective WellOrderingRel

noncomputable def birth (succ : X → Set X) (x : X) : Ordinal :=
  sInf (serial '' {a | x ∈ reach succ a})

theorem birth_witness (succ : X → Set X) (x : X) :
    ∃ a, x ∈ reach succ a ∧ serial a = birth succ x :=
  csInf_mem (s := serial '' {a | x ∈ reach succ a}) ⟨serial x,x,reach_self succ x,rfl⟩

theorem birth_step (succ : X → Set X) {x y : X} (h : y ∈ succ x) :
    birth succ y ≤ birth succ x := by
  obtain ⟨a,ha,ea⟩ := birth_witness succ x
  rw [← ea]
  exact csInf_le (OrderBot.bddBelow _) ⟨a,reach_step ha h,rfl⟩

theorem layer_countable {succ : X → Set X} (hs : ∀ x, (succ x).Countable) (x : X) :
    {y | birth succ y = birth succ x}.Countable := by
  obtain ⟨a,_,ea⟩ := birth_witness succ x
  apply (reach_countable hs a).mono
  intro z eq
  obtain ⟨b,hb,eb⟩ := birth_witness succ z
  rwa [← serial_injective (eb.trans (eq.trans ea.symm))]

end OwnLimit
