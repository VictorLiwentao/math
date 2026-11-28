module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace BouncerNoncommutation

abbrev Word := List Bool

def copies (w : Word) (n : ℕ) : Word := Nat.rec [] (fun _ t => w ++ t) n

theorem length_copies (w : Word) (n : ℕ) : (copies w n).length = w.length * n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change (w ++ copies w n).length = _
    simp [ih,Nat.mul_succ,Nat.add_comm]

structure Half where
  front : Word
  first : Word
  middle : Word
  second : Word
  back : Word

def run (f : Half) (i j : ℕ) : Word :=
  f.front ++ copies f.first i ++ f.middle ++ copies f.second j ++ f.back

def language (f : Half) : Set Word := {w | ∃ i j, run f i j = w}

def aligned (f : Half) : Prop :=
  (f.middle = [] ∨ f.first.head? ≠ f.middle.head?) ∧
  (f.back = [] ∨ f.second.head? ≠ f.back.head?)

def primitive (w : Word) : Prop := ∀ u n, 2 ≤ n → copies u n ≠ w

def mandatory (f g : Half) : Prop :=
  ∃ a b, g.front = f.front ++ copies f.first a ∧ g.first = f.first ∧
    g.middle = f.middle ++ copies f.second b ∧ g.second = f.second ∧ g.back = f.back

def wider : Half := ⟨[],[false,false,true],[],[false,true,true],[]⟩
def narrower : Half := ⟨[false],[false,true,false],[true,true],[false,true,true],[]⟩

theorem primitive_three (a b c : Bool) (different : a ≠ b ∨ a ≠ c) :
    primitive [a,b,c] := by
  intro u n hn eq
  have len := congrArg List.length eq
  rw [length_copies] at len
  change u.length * n = 3 at len
  have h : u.length < 2 := by
    by_contra hh
    have bound := Nat.mul_le_mul (show 2 ≤ u.length by omega) hn
    omega
  cases u with
  | nil => simp at len
  | cons x xs =>
    have nil : xs = [] := List.length_eq_zero_iff.mp (by simp at h; omega)
    subst xs
    have three : n = 3 := by simpa using len
    subst n
    change [x,x,x] = [a,b,c] at eq
    simp at eq
    rcases eq with ⟨rfl,rfl,rfl⟩
    simp at different

theorem shift (i : ℕ) :
    [false] ++ copies narrower.first i =
      copies wider.first i ++ [false] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change wider.first ++ ([false] ++ copies narrower.first i) =
      (wider.first ++ copies wider.first i) ++ [false]
    rw [ih,List.append_assoc]

/-- All exponents are covered; the empty word witnesses strictness. -/
theorem strict_inclusion : language narrower ⊂ language wider := by
  constructor
  · rintro w ⟨i,j,rfl⟩
    refine ⟨i,j+1,?_⟩
    change ([] ++ copies wider.first i ++ [] ++ (wider.second ++ copies wider.second j) ++ []) =
      ([false] ++ copies narrower.first i ++ [true,true] ++ copies wider.second j ++ [])
    rw [shift]
    simp [wider,List.append_assoc]
  · intro rev
    have mem : [] ∈ language wider := ⟨0,0,rfl⟩
    obtain ⟨i,j,e⟩ := rev mem
    cases e

/-- An aligned binary counterexample with two primitive width-three repeaters
on each side. Even excluding all commuting repeater pairs permits strict
language containment without mandatory-copy specialization. -/
theorem noncommuting_counterexample :
    aligned wider ∧ aligned narrower ∧
    (∀ f ∈ [wider,narrower], f.first.length = 3 ∧ f.second.length = 3 ∧
      primitive f.first ∧ primitive f.second ∧
      f.first ++ f.second ≠ f.second ++ f.first) ∧
    language narrower ⊂ language wider ∧ ¬ mandatory wider narrower := by
  refine ⟨by unfold aligned; decide,by unfold aligned; decide,?_,strict_inclusion,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    all_goals exact ⟨rfl,rfl,primitive_three _ _ _ (by decide),primitive_three _ _ _ (by decide),by decide⟩
  · rintro ⟨_,_,_,h,_⟩
    exact (by decide : narrower.first ≠ wider.first) h

end BouncerNoncommutation
