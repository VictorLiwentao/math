module

public import SolvedProblems.SettlingBoundedSearch

@[expose] public section

open Filter Nat.Partrec.Code
open scoped Computability

namespace StrongSettling

open Enumeration

def Dominates (d : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, Computable f → ∀ᶠ x in atTop, f x < d x

/-- A computable bound on a finite window for finding a change after any
given stage, when the eventual set is noncomputable. -/
theorem late_position (A : Enumeration) (hard : ¬Computable A.answer) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ s, s < A.modulus (g s) := by
  classical
  let test (s k : ℕ) := decide (A.read s k.unpair.2 < A.read k.unpair.1 k.unpair.2)
  have eff : Computable₂ test := by
    let fst := Computable.fst.comp (Computable.unpair.comp (Computable.snd (α:=ℕ) (β:=ℕ)))
    let snd := Computable.snd.comp (Computable.unpair.comp (Computable.snd (α:=ℕ) (β:=ℕ)))
    exact ((Primrec.to_comp Primrec.nat_lt.decide).to₂.comp
      (A.effective.comp Computable.fst snd) (A.effective.comp fst snd)).to₂
  have ex (s) : ∃ k, test s k := by
    by_contra! no
    apply hard
    apply (A.effective.comp (Computable.const s) Computable.id).of_eq
    intro x
    obtain ⟨t,ht⟩ := A.attains x
    have deny := no (Nat.pair t x)
    simp [test,ht] at deny
    exact (A.read_le _ _).antisymm deny
  let k (s) := Nat.find (ex s)
  have found (s) : test s (k s) := Nat.find_spec (ex s)
  have ck : Computable k := (Partrec.rfind eff.partrec.to₂).of_eq_tot fun s => by
    apply Nat.mem_rfind.mpr
    constructor
    · exact Part.mem_some_iff.mpr (found s).symm
    · intro m hm
      apply Part.mem_some_iff.mpr
      have no := Nat.find_min (ex s) hm
      cases e : test s m <;> simp_all
  refine ⟨fun x => (k x).unpair.2,Computable.snd.comp (Computable.unpair.comp ck),?_⟩
  intro s
  have yes := found s
  simp only [test,decide_eq_true_eq] at yes
  by_contra! bound
  have hit := A.final_at bound (k s).unpair.2 le_rfl
  exact (hit ▸ yes).not_ge (A.read_le _ _)

theorem monotone_envelope {f : ℕ → ℕ} (cf : Computable f) :
    ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ n, f n≤F n := by
  let F (n : ℕ) := Nat.rec (motive:=fun _ => ℕ) (f 0) (fun i m => max m (f (i+1))) n
  have e : Computable F := Computable.nat_rec Computable.id (Computable.const (f 0))
    (((Primrec.to_comp Primrec.nat_max).to₂.comp (Computable.snd.comp Computable.snd)
      (cf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂)
  refine ⟨F,e,monotone_nat_of_le_succ (fun _ => le_max_left _ _),?_⟩
  intro n
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right ..

theorem modulus_identity_use (A : Enumeration) : IdentityUse A.modulus A.answer :=
  ⟨firstMatch A,firstMatch_partrec A,firstMatch_correct A⟩

/-- Any strong upper representative of a noncomputable c.e. set computes a
dominant function, namely its own settling modulus. -/
theorem dominant_of_strong (A B : Enumeration) (hard : ¬Computable A.answer) (h : Strong A B) :
    Dominates B.modulus ∧ (B.modulus : ℕ →. ℕ) ≤ᵀ (B.answer : ℕ →. ℕ) := by
  refine ⟨?_,(modulus_identity_use B).turing⟩
  obtain ⟨g,cg,late⟩ := late_position A hard
  intro f cf
  obtain ⟨F,cF,mono,bounds⟩ := monotone_envelope cf
  exact (h F g cF cg).mono (fun x hx => (bounds x).trans_lt ((mono (late x).le).trans_lt hx))

/-- The ordinary universal program's totality predicate expressed as a limit
of finite tests with the dominant oracle's settling modulus as fuel. -/
noncomputable def totalTest (B : Enumeration) (c : Program) (n : ℕ) : Bool :=
  allThrough (fun i => (evaln (B.modulus n) c i).isSome) n

theorem totalTest_correct (B : Enumeration) (dom : Dominates B.modulus) (c : Program) :
    (∀ i, (eval c i).Dom) ↔ ∀ᶠ n in atTop, totalTest B c n := by
  constructor
  · intro total
    obtain ⟨time,ct,ok⟩ := total_time total
    obtain ⟨t,te,mono,bounds⟩ := monotone_envelope ct
    filter_upwards [dom t te] with n large
    apply (allThrough_iff _ _).mpr
    intro i hi
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (ok i)
    exact Option.isSome_iff_exists.mpr ⟨v,evaln_mono ((bounds i).trans ((mono hi).trans large.le)) hv⟩
  · intro yes i
    obtain ⟨n,ok,large⟩ := (yes.and (eventually_ge_atTop i)).exists
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((allThrough_iff _ _).mp ok i large)
    exact (evaln_sound hv).1

theorem totalTest_negative (B : Enumeration) (c : Program) (bad : ¬ ∀ i, (eval c i).Dom) :
    ∀ᶠ n in atTop, totalTest B c n = false := by
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  filter_upwards [eventually_ge_atTop i] with n large
  cases h : totalTest B c n with
  | false => rfl
  | true =>
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((allThrough_iff _ _).mp h i large)
    exact (hi (evaln_sound hv).1).elim

end StrongSettling
