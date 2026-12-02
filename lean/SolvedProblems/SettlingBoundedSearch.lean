module

public import SolvedProblems.SettlingEligibility
public import Mathlib.Order.Filter.Finite

@[expose] public section

open Nat.Partrec.Code Filter
namespace StrongSettling
open Enumeration

/-- A use-bounded reduction may diverge on a spurious oracle prefix. On the
true prefix the partial recursive program returns the correct bit. The
nondecreasing computable use bounds the queries for every input through x. -/
def BoundedUse (a b : ℕ → ℕ) : Prop :=
  ∃ h : ℕ → ℕ, Computable h ∧ Monotone h ∧ (∀ i, i≤h i) ∧ ∃ c : Program,
    ∀ i, a i ∈ eval c (Nat.pair i (prefixCode b (h i)))

def allThrough (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n+1 => allThrough p n && p (n+1)

theorem allThrough_iff (p : ℕ → Bool) (n : ℕ) : allThrough p n ↔ ∀ i ≤ n, p i := by
  induction n with
  | zero => simp [allThrough]
  | succ n ih =>
    rw [allThrough, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨a,b⟩ i hi
      rcases Nat.lt_or_eq_of_le hi with small|eq
      · exact a _ (by omega)
      · exact eq ▸ b
    · intro h; exact ⟨fun i hi => h i (by omega),h _ le_rfl⟩

private theorem computableThrough {α : Type*} [Primcodable α] (p : α → ℕ → Bool) (hp : Computable₂ p)
    (g : α → ℕ) (hg : Computable g) : Computable fun a => allThrough (p a) (g a) := by
  have both := (Primrec.to_comp (Primrec.dom_bool₂ (· && ·))).to₂
  have recurses := Computable.nat_rec hg (hp.comp Computable.id (Computable.const 0))
    (both.comp (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine recurses.of_eq fun a => ?_
  generalize g a = n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· && p a (n+1)) ih

private theorem stagePrefix (B : Enumeration) : Computable₂ fun s i => prefixCode (B.read s) i := by
  have pair := (Primrec.to_comp Primrec₂.natPair).to₂
  have recurses := Computable.nat_rec (α := ℕ × ℕ) Computable.snd (B.effective.comp Computable.fst (Computable.const 0))
    (pair.comp (Computable.snd.comp Computable.snd)
      (B.effective.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine recurses.of_eq ?_
  rintro ⟨s,n⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z => Nat.pair z (B.read s (n+1))) ih

/-- For every v≤s, either B has already changed below the use h(v)
or every computation through v has halted and agrees with the current A. -/
def ready (A B : Enumeration) (h : ℕ → ℕ) (c : Program) (s t : ℕ) : Bool :=
  allThrough (fun v =>
    decide (prefixCode (B.read s) (h v) ≠ prefixCode (B.read t) (h v)) ||
    allThrough (fun i => decide (evaln t c (Nat.pair i (prefixCode (B.read s) (h i))) = some (A.read t i))) v) s

theorem ready_computable (A B : Enumeration) {h : ℕ → ℕ} (hh : Computable h) (c : Program) :
    Computable₂ (ready A B h c) := by
  let T := (ℕ × ℕ) × ℕ
  have s : Computable (fun a : T => a.1.1) := Computable.fst.comp Computable.fst
  have t : Computable (fun a : T => a.1.2) := Computable.snd.comp Computable.fst
  have z : Computable (fun a : T => a.2) := Computable.snd
  have atS := (stagePrefix B).comp s (hh.comp z)
  have atT := (stagePrefix B).comp t (hh.comp z)
  have eq : Computable₂ (fun n m : ℕ => decide (n=m)) := (Primrec.to_comp Primrec.eq.decide).to₂
  have diff := (Primrec.dom_bool (!·)).to_comp.comp (eq.comp atS atT)
  have args := (Primrec.to_comp Primrec₂.natPair).to₂.comp z atS
  have sim := primrec_evaln.to_comp.comp ((t.pair (Computable.const c)).pair args)
  have current := Computable.option_some.comp (A.effective.comp t z)
  have agrees := ((Primrec.to_comp Primrec.eq.decide).to₂.comp sim current).to₂
  have partialCheck : Computable (fun a : T => allThrough
      (fun i => decide (evaln a.1.2 c (Nat.pair i (prefixCode (B.read a.1.1) (h i))) = some (A.read a.1.2 i))) a.2) :=
    computableThrough _ (agrees.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂ Prod.snd z
  apply computableThrough _ _ Prod.fst Computable.fst
  apply (((Primrec.to_comp (Primrec.dom_bool₂ (· || ·))).to₂.comp diff partialCheck)).of_eq
  rintro ⟨⟨s,t⟩,i⟩
  simp

private theorem finite_tail (P : ℕ → ℕ → Prop) (n : ℕ) (each : ∀ i ≤ n, ∀ᶠ t in atTop, P i t) :
    ∀ᶠ t in atTop, ∀ i ≤ n, P i t := by
  have hs := (eventually_all_finite (Finset.range (n+1)).finite_toSet).mpr
    (fun i hi => each i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  simpa only [Finset.mem_coe,Finset.mem_range,Nat.lt_succ_iff] using hs

theorem ready_eventually (A B : Enumeration) (h : ℕ → ℕ) (mono : Monotone h) (c : Program)
    (correct : ∀ i, A.answer i ∈ eval c (Nat.pair i (prefixCode B.answer (h i)))) (s : ℕ) :
    ∀ᶠ t in atTop, ready A B h c s t := by
  simp only [ready,allThrough_iff]
  apply finite_tail
  intro v _
  by_cases final : prefixCode (B.read s) (h v) = prefixCode B.answer (h v)
  · have matchAt {i : ℕ} (il : i≤v) : prefixCode (B.read s) (h i) = prefixCode B.answer (h i) :=
      (prefix_eq _).mpr (fun j hj => (prefix_eq _).mp final _ (hj.trans (mono il)))
    have tail := finite_tail (fun i t => evaln t c (Nat.pair i (prefixCode (B.read s) (h i))) = some (A.read t i)) v (by
      intro i il
      obtain ⟨k,hk⟩ := evaln_complete.mp (correct i)
      apply eventually_atTop.mpr
      refine ⟨max k (A.modulus i), fun t later => ?_⟩
      rw [matchAt il,A.final_at ((le_max_right ..).trans later) i le_rfl]
      exact evaln_mono ((le_max_left ..).trans later) hk)
    apply tail.mono
    intro t all
    have good := (allThrough_iff _ _).mpr (fun i hi => decide_eq_true (all i hi))
    simp [good]
  · apply eventually_atTop.mpr
    refine ⟨B.modulus (h v),fun t after => ?_⟩
    have settled := (prefix_eq _).mpr (B.final_at after)
    simp [settled,final]

end StrongSettling
