module

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace SeriesParallelWitness

/-- Finite series-parallel orders are formed by parallel or ordinal sums.
A finite chain is already an iterated ordinal sum of singletons. -/
inductive SP {V : Type*} (R : V → V → Prop) : Set V → Prop where
  | chain {A} (h : ∀ x ∈ A, ∀ y ∈ A, R x y ∨ R y x) : SP R A
  | parallel {A B} (a : SP R A) (b : SP R B) (sep : ∀ x ∈ A, x ∉ B)
      (h : ∀ x ∈ A, ∀ y ∈ B, ¬R x y ∧ ¬R y x) : SP R (A ∪ B)
  | series {A B} (a : SP R A) (b : SP R B) (sep : ∀ x ∈ A, x ∉ B)
      (h : ∀ x ∈ A, ∀ y ∈ B, R x y) : SP R (A ∪ B)

def NFree {V : Type*} (R : V → V → Prop) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    R a b → R c b → R c d → (¬R a c ∧ ¬R c a) → (¬R a d ∧ ¬R d a) →
      (¬R b d ∧ ¬R d b) → False

theorem sp_nfree {V : Type*} {R : V → V → Prop} {S : Set V} (sp : SP R S) : NFree R S := by
  induction sp with
  | chain h =>
    intro a ha b hb c hc d hd _ _ _ ac _ _
    rcases h a ha c hc with e|e
    · exact ac.1 e
    · exact ac.2 e
  | @parallel A B _ _ sep no ia ib =>
    intro a ha b hb c hc d hd ab cb cd ac ad bd
    have eqSide {x y : V} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (r : R x y) : x ∈ A ↔ y ∈ A :=
      ⟨fun h => hy.elim id (fun b => False.elim ((no _ h _ b).1 r)),
       fun h => hx.elim id (fun b => False.elim ((no _ h _ b).2 r))⟩
    have ab' := eqSide ha hb ab
    have cb' := eqSide hc hb cb
    have cd' := eqSide hc hd cd
    by_cases h : a ∈ A
    · exact ia _ h _ (ab'.mp h) _ (cb'.mpr (ab'.mp h)) _ (cd'.mp (cb'.mpr (ab'.mp h))) ab cb cd ac ad bd
    · exact ib _ (ha.resolve_left h) _ (hb.resolve_left (h ∘ ab'.mpr)) _
        (hc.resolve_left (h ∘ ab'.mpr ∘ cb'.mp)) _ (hd.resolve_left (h ∘ ab'.mpr ∘ cb'.mp ∘ cd'.mpr))
        ab cb cd ac ad bd
  | @series A B _ _ sep yes ia ib =>
    intro a ha b hb c hc d hd ab cb cd ac ad bd
    have eqSide {x y : V} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (r : ¬R x y ∧ ¬R y x) : x ∈ A ↔ y ∈ A :=
      ⟨fun h => hy.elim id (fun b => False.elim (r.1 (yes _ h _ b))),
       fun h => hx.elim id (fun b => False.elim (r.2 (yes _ h _ b)))⟩
    have ac' := eqSide ha hc ac
    have ad' := eqSide ha hd ad
    have bd' := eqSide hb hd bd
    by_cases h : a ∈ A
    · exact ia _ h _ (bd'.mpr (ad'.mp h)) _ (ac'.mp h) _ (ad'.mp h) ab cb cd ac ad bd
    · exact ib _ (ha.resolve_left h) _ (hb.resolve_left (h ∘ ad'.mpr ∘ bd'.mp)) _
        (hc.resolve_left (h ∘ ac'.mpr)) _ (hd.resolve_left (h ∘ ad'.mpr)) ab cb cd ac ad bd

end SeriesParallelWitness
