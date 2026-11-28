module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Basic

@[expose] public section

namespace CyclicPropagation

/-- Each gate reads only its own finite word of input ports. A circuit is
evaluated after the primary inputs are fixed. -/
abbrev System (V : Type*) := V → (V → Bool) → Bool

def Solution {V : Type*} (F : System V) (s : V → Bool) := ∀ v, s v = F v s

def Extends {V : Type*} (partialState : V → Option Bool) (s : V → Bool) :=
  ∀ v b, partialState v = some b → s v = b

/-- A gate is set exactly when all completing assignments agree on its output.
The definition allows dependencies on the same predecessor through several ports. -/
def Forced {V : Type*} (F : System V) (partialState : V → Option Bool) (v : V) (b : Bool) :=
  ∀ s, Extends partialState s → F v s = b

inductive Derives {V : Type*} [DecidableEq V] (F : System V) : (V → Option Bool) → Prop
  | initial : Derives F (fun _ => none)
  | step {p : V → Option Bool} (previous : Derives F p) (v : V) (val : Bool)
      (fresh : p v = none) (deduced : Forced F p v val) :
      Derives F (fun w => if w = v then some val else p w)

theorem derivation_sound {V : Type*} [DecidableEq V] {F : System V} {p : V → Option Bool}
    (d : Derives F p) {s : V → Bool} (solution : Solution F s) : Extends p s := by
  induction d with
  | initial => simp [Extends]
  | @step p prev v val _ h ih =>
    intro w b hb
    by_cases eq : w=v
    · subst w
      have eq : val = b := by simpa using hb
      exact ((solution v).trans (h s ih)).trans eq
    · exact ih w b (by simpa [eq] using hb)

theorem derivation_forces_known {V : Type*} [DecidableEq V] {F : System V}
    {p : V → Option Bool} (d : Derives F p) : ∀ v b, p v = some b → Forced F p v b := by
  induction d with
  | initial => simp
  | @step p prev w val fresh set ih =>
    intro v b eq x agrees
    have prior : Extends p x := by
      intro k t hk
      by_cases kw : k=w
      · subst k
        rw [fresh] at hk
        contradiction
      · exact agrees k t (by simpa [kw] using hk)
    by_cases vw : v=w
    · subst v
      have e : val=b := by simpa using eq
      exact (set x prior).trans e
    · exact ih v b (by simpa [vw] using eq) x prior

def Closed {V : Type*} (F : System V) (p : V → Option Bool) :=
  ∀ v, p v = none → ∀ b, ¬ Forced F p v b

def endpoint {V : Type*} (p : V → Option Bool) (bit : Bool) : V → Bool :=
  fun v => (p v).getD bit

theorem endpoint_extends {V : Type*} (p : V → Option Bool) (bit : Bool) : Extends p (endpoint p bit) :=
  fun v b h => by simp [endpoint,h]

/-- For monotone gates, a closed reachable partial state admits both extreme
completions as solutions. This is the fixed-point argument after positive
sign normalization, and requires no finiteness assumption. -/
theorem monotone_extremes {V : Type*} [DecidableEq V] {F : System V} (mono : ∀ v, Monotone (F v))
    {p : V → Option Bool} (reachable : Derives F p) (closed : Closed F p) (bit : Bool) :
    Solution F (endpoint p bit) := by
  intro v
  cases h : p v with
  | some b =>
    have e := derivation_forces_known reachable v b h _ (endpoint_extends p bit)
    simpa [endpoint,h] using e.symm
  | none =>
    have bounds (s : V → Bool) (hs : Extends p s) : endpoint p false ≤ s ∧ s ≤ endpoint p true := by
      constructor <;> intro w <;> cases hw : p w with
      | none => simp [endpoint,hw]
      | some b => simp [endpoint,hw,hs w b hw]
    cases bit with
    | false =>
      simp only [endpoint,h,Option.getD_none]
      by_contra ne
      have e : F v (endpoint p false) = true := by cases q : F v (endpoint p false) <;> simp_all
      apply closed v h true
      intro s hs
      have bound := mono v (bounds s hs).1
      rw [e] at bound
      cases res : F v s <;> simp_all
      exact (by decide : ¬(true ≤ false)) bound
    | true =>
      simp only [endpoint,h,Option.getD_none]
      by_contra ne
      have e : F v (endpoint p true) = false := by cases q : F v (endpoint p true) <;> simp_all
      apply closed v h false
      intro s hs
      have bound := mono v (bounds s hs).2
      rw [e] at bound
      cases res : F v s <;> simp_all
      exact (by decide : ¬(true ≤ false)) bound

theorem monotone_unique_settles {V : Type*} [DecidableEq V] {F : System V}
    (mono : ∀ v, Monotone (F v)) (unique : ∃! s, Solution F s) {p : V → Option Bool}
    (d : Derives F p) (closed : Closed F p) : ∀ v, ∃ b, p v = some b := by
  intro v
  cases h : p v with
  | some b => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨s,_,hs⟩ := unique
    have e := (hs _ (monotone_extremes mono d closed false)).trans
      (hs _ (monotone_extremes mono d closed true)).symm
    have := congrFun e v
    simp [endpoint,h] at this

/-- Three feedback wires of the XOR circuit. -/
inductive Wire | a | b | c deriving DecidableEq
open Wire

def xorSystem (input : Bool) : System Wire
  | a, s => s b ^^ input
  | b, s => s c ^^ input
  | c, s => s a ^^ s b

def assignment (input : Bool) : Wire → Bool
  | a | c => input
  | b => false

theorem unique_assignment (x : Bool) : ∃! s, Solution (xorSystem x) s := by
  refine ⟨assignment x,fun v => ?_,fun s hs => ?_⟩
  · cases x <;> cases v <;> rfl
  · have ha := hs a
    have hb := hs b
    have hc := hs c
    simp only [xorSystem] at ha hb hc
    funext v
    cases x <;> cases v <;> cases h₁ : s a <;> cases h₂ : s b <;> cases h₃ : s c <;>
      simp_all [assignment]

theorem no_first_gate (x : Bool) (v : Wire) (bit : Bool) :
    ¬ Forced (xorSystem x) (fun _ => none) v bit := by
  intro h
  let z : Wire → Bool := fun _ => false
  let u : Wire → Bool := fun w => match w with | a => false | b | c => true
  have hz := h z (by simp [Extends])
  have hu := h u (by simp [Extends])
  cases v <;> cases x <;> cases bit <;> simp_all [xorSystem,z,u]

theorem stalled (x : Bool) {p : Wire → Option Bool} (h : Derives (xorSystem x) p) :
    p = fun _ => none := by
  induction h with
  | initial => rfl
  | @step p prev v bit fresh set ih =>
    subst p
    exact (no_first_gate x v bit set).elim

/-- Each XOR gate requires both inputs. Already the three internal
dependencies form a strict cycle, regardless of the primary-input delay. -/
theorem no_finite_delays : ¬ ∃ t : Wire → ℕ, t b < t a ∧ t c < t b ∧ t a < t c := by
  rintro ⟨t,h₁,h₂,h₃⟩
  exact (lt_irrefl _) ((h₃.trans h₂).trans h₁)

/-- Legality on every primary input is compatible with every feedback wire
remaining unknown, and with the nonexistence of finite XOR delays. -/
theorem legal_unsettled : (∀ x, ∃! s, Solution (xorSystem x) s) ∧
    (∀ x p, Derives (xorSystem x) p → ∀ v, p v = none) ∧
    ¬ ∃ t : Wire → ℕ, t b < t a ∧ t c < t b ∧ t a < t c :=
  ⟨unique_assignment,fun x _ h v => congrFun (stalled x h) v,no_finite_delays⟩

end CyclicPropagation
