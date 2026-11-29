module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.TuringDegree
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace MemorylessOracle

open Set
open Nat.Partrec.Code
open scoped Computability

def Intersection (L : ℕ → Set ℕ) (x : ℕ) : Set ℕ :=
  {y | ∀ i, x ∈ L i → y ∈ L i}

/-- Each queried datum determines the whole output set. A complete text
can enumerate its language in any order with arbitrarily many repeats. -/
def Successful (L G : ℕ → Set ℕ) : Prop :=
  (∀ x, (G x).Infinite) ∧ ∀ i (text : ℕ → ℕ), range text = L i →
    ∃ n, ∀ t ≥ n, G (text t) ⊆ L i

theorem semantic (L G : ℕ → Set ℕ) :
    Successful L G ↔ (∀ x, (G x).Infinite) ∧ ∀ x, G x ⊆ Intersection L x := by
  classical
  constructor
  · rintro ⟨inf,ok⟩
    refine ⟨inf,fun x y hy i hx => ?_⟩
    let e (n : ℕ) := if n%2=0 then x else if n/2 ∈ L i then n/2 else x
    have complete : range e = L i := by
      ext v
      constructor
      · rintro ⟨n,rfl⟩
        dsimp [e]
        split
        · exact hx
        · split <;> assumption
      · intro hv
        exact ⟨v*2+1,by simp [e,hv,show (v*2+1)/2=v by omega]⟩
    obtain ⟨n,hn⟩ := ok i e complete
    have late := hn (2*n) (by omega)
    exact late (show y ∈ G (e (2*n)) by simpa [e] using hy)
  · rintro ⟨inf,sub⟩
    exact ⟨inf,fun i e eq => ⟨0,fun t _ y hy => sub _ hy i (eq ▸ mem_range_self t)⟩⟩

/-- A total oracle stream enumerates each requested infinite output set. A
single function takes the pair of the datum and the output index. -/
def Implements (O : ℕ →. ℕ) (L : ℕ → Set ℕ) : Prop :=
  ∃ e : ℕ → ℕ, (e : ℕ →. ℕ) ≤ᵀ O ∧ Successful L (fun x => range (fun n => e (Nat.pair x n)))

def DecidablePresentation (L : ℕ → Set ℕ) : Prop :=
  ∃ m : ℕ → Bool, Computable m ∧ ∀ i x, x ∈ L i ↔ m (Nat.pair i x) = true

def Universal (O : ℕ →. ℕ) : Prop :=
  ∀ L : ℕ → Set ℕ, DecidablePresentation L → (∀ i, (L i).Infinite) →
    (∃ G, Successful L G) → Implements O L

noncomputable def halts (q : ℕ) : ℕ := by
  classical
  exact if (eval (Denumerable.ofNat Nat.Partrec.Code q.unpair.1) q.unpair.2).Dom then 1 else 0

/-- Natural-number total functions computable relative to one partial oracle. -/
abbrev Rel (O : ℕ →. ℕ) (f : ℕ → ℕ) : Prop := Nat.RecursiveIn {O} f

theorem rel_iff (O : ℕ →. ℕ) (f : ℕ → ℕ) : Rel O f ↔ (f : ℕ →. ℕ) ≤ᵀ O :=
  RecursiveIn.iff_nat.symm

theorem rel_comp {O : ℕ →. ℕ} {f g : ℕ → ℕ} (hf : Rel O f) (hg : Rel O g) :
    Rel O (fun n => f (g n)) := (hf.comp hg).of_eq fun _ => Part.bind_some ..

theorem rel_pair {O : ℕ →. ℕ} {f g : ℕ → ℕ} (hf : Rel O f) (hg : Rel O g) :
    Rel O (fun n => Nat.pair (f n) (g n)) := (hf.pair hg).of_eq fun n => by
  change (Nat.pair <$> (pure (f n) : Part ℕ) <*> pure (g n)) = pure _
  simp only [map_pure,pure_seq]

theorem rel_of_comp {O : ℕ →. ℕ} {f : ℕ → ℕ} (hf : Computable f) : Rel O f :=
  (Partrec.nat_iff.mp hf.partrec).recursiveIn

theorem rel_search {O : ℕ →. ℕ} {test : ℕ → ℕ} (h : Rel O test)
    (fin : ∀ n, ∃ t, test (Nat.pair n t) = 0) :
    Rel O (fun n => Nat.find (fin n)) := by
  apply h.rfind.of_eq_tot
  intro n
  apply Nat.mem_rfind.mpr
  constructor
  · change true ∈ Part.some (decide (test (Nat.pair n (Nat.find (fin n))) = 0))
    simp [Nat.find_spec (fin n)]
  · intro t ht
    change false ∈ Part.some (decide (test (Nat.pair n t) = 0))
    simp [Nat.find_min (fin n) ht]

end MemorylessOracle
