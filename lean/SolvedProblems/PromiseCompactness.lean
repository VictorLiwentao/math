module

public import SolvedProblems.PromiseCharge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace PromiseCharge
open Set Filter
universe u

def solutions {X : Type u} (C : Set (Clause X)) : Filter (X → Bool) where
  sets P := ∃ l : List (Clause X), (∀ q ∈ l, q ∈ C) ∧
    ∀ v : X → Bool, (∀ q ∈ l, sat 1 (fun x => (v x).toNat) q) → v ∈ P
  univ_sets := ⟨[],by simp,fun _ _ => trivial⟩
  sets_of_superset := fun ⟨l,hl,hp⟩ inc => ⟨l,hl,fun v hv => inc (hp v hv)⟩
  inter_sets := by
    rintro p q ⟨l,hl,lp⟩ ⟨r,hr,rp⟩
    exact ⟨l++r,fun c hc => (List.mem_append.mp hc).elim (hl _) (hr _),
      fun v hv => ⟨lp v fun c hc => hv c (List.mem_append_left _ hc),
        rp v fun c hc => hv c (List.mem_append_right _ hc)⟩⟩

theorem converse (d : ℕ) (extend : UltrafilterLemma.{u}) : Compact.{u} d := by
  classical
  intro X C localC
  have proper : (solutions C).NeBot := by
    refine ⟨fun eq => ?_⟩
    have hem : (∅ : Set (X → Bool)) ∈ solutions C := eq ▸ mem_bot
    obtain ⟨l,hl,impossible⟩ := hem
    obtain ⟨v,hv⟩ := localC l hl
    exact impossible v hv
  obtain ⟨U,ext,proper,ultra⟩ := extend (X → Bool) (solutions C) proper
  let bit (x : X) : Bool := decide ({v : X → Bool | v x = true} ∈ U)
  have agree (x : X) : ∀ᶠ v : X → Bool in U, v x = bit x := by
    by_cases h : {v : X → Bool | v x = true} ∈ U
    · change {v : X → Bool | v x = bit x} ∈ U
      simpa only [bit,decide_eq_true h] using h
    · have no := (ultra {v : X → Bool | v x = true}).resolve_left h
      filter_upwards [no] with v hv
      simpa [bit,h] using Bool.eq_false_iff.mpr hv
  have realC (q) (hq : q ∈ C) : sat 1 (fun x => (bit x).toNat) q := by
    have hq' : ∀ᶠ v : X → Bool in U, sat 1 (fun x => (v x).toNat) q :=
      ext ⟨[q],fun r hr => (List.mem_singleton.mp hr) ▸ hq,fun v hv => hv q List.mem_cons_self⟩
    haveI : U.NeBot := proper
    cases q with
    | zero x =>
      obtain ⟨v,hv,eq⟩ := (hq'.and (agree x)).exists
      change (bit x).toNat = 0
      exact eq ▸ hv
    | full x =>
      obtain ⟨v,hv,eq⟩ := (hq'.and (agree x)).exists
      change (bit x).toNat = 1
      exact eq ▸ hv
    | plus x y z =>
      obtain ⟨v,hv,hx,hy,hz⟩ := (hq'.and ((agree x).and ((agree y).and (agree z)))).exists
      change (bit x).toNat + (bit y).toNat = (bit z).toNat
      change (v x).toNat + (v y).toNat = (v z).toNat at hv
      rwa [hx,hy,hz] at hv
  have bd (v : Bool) : d * v.toNat ≤ d := by cases v <;> simp
  refine ⟨fun x => d * (bit x).toNat,fun x => bd (bit x),?_⟩
  intro q hq
  have h := realC q hq
  cases q with
  | zero x => change (bit x).toNat = 0 at h; simp [sat,h]
  | full x => change (bit x).toNat = 1 at h; simp [sat,h]
  | plus x y z =>
    change (bit x).toNat + (bit y).toNat = (bit z).toNat at h
    simp only [sat,← Nat.mul_add,h]

theorem equivalence (d : ℕ) (pos : 0 < d) : Compact.{u} d ↔ UltrafilterLemma.{u} :=
  ⟨implication pos,converse d⟩

/-- Summing the input bits and scaling their sum gives a symmetric operation
preserving both endpoint predicates and the partial-addition relation. -/
theorem symmetric_operation (k m : ℕ) (h : k ∣ m) :
    ∃ g : (Fin k → Bool) → ℕ, (∀ v, g v ≤ m) ∧ g (fun _ => false) = 0 ∧
      g (fun _ => true) = m ∧ (∀ (p : Equiv.Perm (Fin k)) v, g (v ∘ p) = g v) ∧
      ∀ x y z, (∀ i, (x i).toNat + (y i).toNat = (z i).toNat) → g x + g y = g z := by
  obtain ⟨a,rfl⟩ := h
  let g (v : Fin k → Bool) := (∑ i, (v i).toNat) * a
  refine ⟨g,?_,by simp [g],by simp [g],?_,?_⟩
  · intro v
    apply Nat.mul_le_mul_right
    calc _ ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ => by cases v i <;> decide
         _ = k := by simp
  · intro p v
    exact congrArg (· * a) (Equiv.sum_comp p (fun i => (v i).toNat))
  · intro x y z hz
    dsimp [g]
    rw [← Nat.add_mul,← Finset.sum_add_distrib]
    exact congrArg (· * a) (Finset.sum_congr rfl fun i _ => hz i)

/-- The positive examples for the original questions: each finite list of
positive arities occurs together in a template whose compactness implies UFL. -/
theorem finite_arities (L : List ℕ) (pos : ∀ k ∈ L, 0 < k) :
    ∃ m > 0, (Compact.{u} m ↔ UltrafilterLemma.{u}) ∧
      ∀ k ∈ L, ∃ g : (Fin k → Bool) → ℕ, (∀ v, g v ≤ m) ∧ g (fun _ => false) = 0 ∧
        g (fun _ => true) = m ∧ (∀ (p : Equiv.Perm (Fin k)) v, g (v ∘ p) = g v) ∧
        ∀ x y z, (∀ i, (x i).toNat + (y i).toNat = (z i).toNat) → g x + g y = g z := by
  have hp := List.prod_pos pos
  exact ⟨L.prod,hp,equivalence _ hp,fun k hk => symmetric_operation k _ (List.dvd_prod hk)⟩

end PromiseCharge
