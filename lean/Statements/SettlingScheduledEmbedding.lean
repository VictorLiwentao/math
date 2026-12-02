module

public import Mathlib.Computability.TuringDegree
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.RE
public import Mathlib.Order.Filter.Finite
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

section

open Filter
namespace StrongSettling

/-- A computably enumerable set is presented by its increasing computable
array of 0/1 stage approximations. Stage zero may already contain entries. -/
structure Enumeration where
  read : ℕ → ℕ → ℕ
  effective : Computable₂ read
  bit : ∀ s x, read s x ≤ 1
  increases : ∀ {s t}, s ≤ t → ∀ x, read s x ≤ read t x

namespace Enumeration

noncomputable def answer (E : Enumeration) (x : ℕ) : ℕ := by
  classical
  exact if ∃ s, E.read s x = 1 then 1 else 0

theorem read_le (E : Enumeration) (s x : ℕ) : E.read s x ≤ E.answer x := by
  classical
  unfold answer
  split
  · exact E.bit _ _
  · rename_i h
    have v := E.bit s x
    have n : E.read s x ≠ 1 := fun e => h ⟨_,e⟩
    exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne v n)

theorem attains (E : Enumeration) (x : ℕ) : ∃ s, E.read s x = E.answer x := by
  classical
  by_cases h : ∃ s, E.read s x = 1
  · simp [answer,h]
  · have bound := E.read_le 0 x
    simp only [answer,h,ite_false] at bound ⊢
    exact ⟨0,Nat.eq_zero_of_le_zero bound⟩

/-- A pairing code for exactly the answers at inputs 0 through x. -/
def prefixCode (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | x+1 => Nat.pair (prefixCode f x) (f (x+1))

theorem prefix_eq {f g : ℕ → ℕ} (x : ℕ) :
    prefixCode f x = prefixCode g x ↔ ∀ i ≤ x, f i = g i := by
  induction x with
  | zero => simp [prefixCode]
  | succ x ih =>
    rw [prefixCode,prefixCode,Nat.pair_eq_pair,ih]
    constructor
    · rintro ⟨h,last⟩ i hi
      by_cases eq : i=x+1
      · simpa [eq] using last
      · exact h _ (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi eq))
    · intro h
      exact ⟨fun i hi => h _ (Nat.le_succ_of_le hi), h _ le_rfl⟩

theorem stable_prefix (E : Enumeration) (x : ℕ) :
    ∃ s, prefixCode (E.read s) x = prefixCode E.answer x := by
  induction x with
  | zero => simpa [prefixCode] using E.attains 0
  | succ x ih =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨t,ht⟩ := E.attains (x+1)
    use max s t
    apply (prefix_eq _).mpr
    intro i hi
    apply le_antisymm (E.read_le _ _)
    by_cases eq : i=x+1
    · subst i
      rw [← ht]
      exact E.increases (le_max_right _ _) _
    · rw [← (prefix_eq _).mp h i (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi eq))]
      exact E.increases (le_max_left _ _) _

/-- The first stage by which every answer up to x is final, equivalently
the last entry stage below or at x (zero when nothing enters). -/
noncomputable def modulus (E : Enumeration) (x : ℕ) : ℕ := by
  classical
  exact Nat.find (E.stable_prefix x)

theorem final_at (E : Enumeration) {x s : ℕ} (hs : E.modulus x ≤ s) (i : ℕ) (hi : i ≤ x) :
    E.read s i = E.answer i := by
  classical
  have h : prefixCode (E.read (E.modulus x)) x = prefixCode E.answer x := Nat.find_spec (E.stable_prefix x)
  apply le_antisymm (E.read_le _ _)
  rw [← (prefix_eq _).mp h i hi]
  exact E.increases hs _

theorem modulus_le_iff (E : Enumeration) (x s : ℕ) :
    E.modulus x ≤ s ↔ ∀ i ≤ x, E.read s i = E.answer i := by
  classical
  exact ⟨fun h => E.final_at h,fun h => Nat.find_min' (E.stable_prefix x) ((prefix_eq _).mpr h)⟩

theorem modulus_mono (E : Enumeration) : Monotone E.modulus := by
  intro x y h
  apply (E.modulus_le_iff _ _).mpr
  exact fun i hi => E.final_at (x:=y) le_rfl i (hi.trans h)

end Enumeration

/-- Strong settling-time domination in the sense of Csima and Shore. -/
def Strong (A B : Enumeration) : Prop :=
  ∀ f g : ℕ → ℕ, Computable f → Computable g →
    ∀ᶠ x in atTop, f (A.modulus (g x)) < B.modulus x

end StrongSettling

end

section

namespace StrongSettling

open Enumeration
open scoped Computability

/-- Identity-bounded oracle use: an ordinary partial recursive routine
receives x and the code of the oracle's answers at precisely 0,...,x. -/
def IdentityUse (a b : ℕ → ℕ) : Prop :=
  ∃ p : ℕ →. ℕ, Partrec p ∧ ∀ x, a x ∈ p (Nat.pair x (prefixCode b x))

private theorem rel_pair {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (h : Nat.RecursiveIn O (fun n => Part.some (f n))) (k : Nat.RecursiveIn O (fun n => Part.some (g n))) :
    Nat.RecursiveIn O (fun x => Part.some (Nat.pair (f x) (g x))) :=
  (h.pair k).of_eq fun n => by
    change (Nat.pair <$> (pure (f n) : Part ℕ) <*> pure (g n)) = pure _
    simp only [map_pure, pure_seq]

private theorem rel_comp {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (h : Nat.RecursiveIn O (fun n => Part.some (f n))) (k : Nat.RecursiveIn O (fun n => Part.some (g n))) :
    Nat.RecursiveIn O (fun x => Part.some (f (g x))) :=
  (h.comp k).of_eq fun _ => Part.bind_some ..

/-- The finite prefix itself is recursive in the characteristic oracle. -/
theorem prefix_relative (f : ℕ → ℕ) :
    (fun n => Part.some (prefixCode f n)) ≤ᵀ (f : ℕ →. ℕ) := by
  let O : Set (ℕ →. ℕ) := {(f : ℕ →. ℕ)}
  have obs : Nat.RecursiveIn O f := .oracle _ (by simp [O])
  have z : Nat.RecursiveIn O (fun _ => Part.some (f 0)) := (Nat.Primrec.const (f 0)).recursiveIn
  have firstProjection : Nat.RecursiveIn O (fun n => Part.some n.unpair.1) := .left
  have secondProjection : Nat.RecursiveIn O (fun n => Part.some n.unpair.2) := .right
  have step := rel_pair (rel_comp secondProjection secondProjection) (rel_comp obs (rel_comp Nat.RecursiveIn.succ (rel_comp firstProjection secondProjection)))
  have recursion := z.prec step
  have main : Nat.RecursiveIn O (fun n => Part.some (prefixCode f n.unpair.2)) := by
    refine recursion.of_eq fun n => ?_
    obtain ⟨⟨a,k⟩,rfl⟩ := Nat.pairEquiv.surjective n
    change _ = Part.some (prefixCode f (Nat.pair a k).unpair.2)
    rw [show Nat.pairEquiv (a,k) = Nat.pair a k from rfl]
    simp only [Nat.unpair_pair]
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (congrArg (fun v : Part ℕ => v.bind fun i => Part.some (Nat.pair i (f (k+1)))) ih).trans
        (Part.bind_some ..)
  apply RecursiveIn.iff_nat.mpr
  have key := rel_pair (O := O) Nat.RecursiveIn.zero (Nat.Primrec.id.recursiveIn)
  simpa only [Nat.unpair_pair,id_eq,O] using rel_comp main key

theorem IdentityUse.turing {a b : ℕ → ℕ} (useBound : IdentityUse a b) :
    (a : ℕ →. ℕ) ≤ᵀ (b : ℕ →. ℕ) := by
  obtain ⟨p, code, hp⟩ := useBound
  apply RecursiveIn.iff_nat.mpr
  have pair := rel_pair (Nat.Primrec.id.recursiveIn) (RecursiveIn.iff_nat.mp (prefix_relative b))
  refine ((Partrec.nat_iff.mp code).recursiveIn.comp pair).of_eq_tot fun x => ?_
  change a x ∈ (Part.some (Nat.pair x (prefixCode b x))).bind p
  exact Part.mem_bind_iff.mpr ⟨_,Part.mem_some _,hp x⟩

end StrongSettling

end

section
open Filter
open scoped Computability
namespace StrongSettling

open Enumeration

private theorem computablePrefix (E : Enumeration) : Computable₂ (fun s x => prefixCode (E.read s) x) := by
  let update (p : ℕ × ℕ) (step : ℕ × ℕ) := Nat.pair step.2 (E.read p.1 (step.1+1))
  have h : Computable₂ update := ((Primrec.to_comp Primrec₂.natPair).to₂.comp
    (Computable.snd.comp Computable.snd)
    (E.effective.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  have c := Computable.nat_rec (α := ℕ × ℕ) Computable.snd (E.effective.comp Computable.fst (Computable.const 0)) h
  refine c.of_eq ?_
  rintro ⟨s,x⟩
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg (fun p => Nat.pair p (E.read s (x+1))) ih

/-- Look for the first stage having exactly the prescribed finite prefix.
For a spurious prefix this search may run forever. -/
noncomputable def firstMatch (B : Enumeration) (p : ℕ) : Part ℕ :=
  Nat.rfind fun s => Part.some (decide (prefixCode (B.read s) p.unpair.1 = p.unpair.2))

theorem firstMatch_partrec (B : Enumeration) : Partrec (firstMatch B) := by
  apply Partrec.rfind
  have stageCode := (computablePrefix B).comp (Computable.snd (α := ℕ) (β := ℕ))
    (Computable.fst.comp (Computable.unpair.comp Computable.fst))
  have expectedCode : Computable fun a : ℕ × ℕ => a.1.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.fst)
  exact ((Primrec.to_comp Primrec.eq.decide).to₂.comp stageCode expectedCode).partrec.to₂

theorem firstMatch_correct (B : Enumeration) (x : ℕ) :
    B.modulus x ∈ firstMatch B (Nat.pair x (prefixCode B.answer x)) := by
  apply Nat.mem_rfind.mpr
  simp only [Nat.unpair_pair,Part.mem_some_iff]
  constructor
  · exact (decide_eq_true ((prefix_eq x).mpr (B.final_at le_rfl))).symm
  · intro s hs
    exact (decide_eq_false (fun e => hs.not_ge ((B.modulus_le_iff x s).mpr ((prefix_eq x).mp e)))).symm

private theorem boundedTable (f : ℕ → ℕ) (N : ℕ) : Primrec (fun n => if n < N then f n else 0) := by
  induction N with
  | zero => simpa using (Primrec.const (α := ℕ) 0)
  | succ n ih =>
    refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const n)) (Primrec.const (f n)) ih).of_eq fun x => ?_
    by_cases eq : x=n
    · simp [eq]
    · by_cases small : x<n <;> simp [eq,small,show x<n+1 ↔ x<n by omega]

/-- Eventual domination of the settling moduli already suffices for the
identity-use reduction. The machine queries the finite oracle prefix and
waits for the observed enumeration to agree with all its answers. -/
theorem reduction_of_eventual (A B : Enumeration) (dom : ∀ᶠ x in atTop, A.modulus x ≤ B.modulus x) :
    IdentityUse A.answer B.answer := by
  obtain ⟨N,bound⟩ := eventually_atTop.mp dom
  let finish (p s : ℕ) := if p.unpair.1 < N then (if p.unpair.1 < N then A.answer p.unpair.1 else 0)
    else A.read s p.unpair.1
  let xOf : ℕ×ℕ → ℕ := fun q => q.1.unpair.1
  have xc : Computable xOf := Computable.fst.comp (Computable.unpair.comp Computable.fst)
  have small := (Primrec.to_comp Primrec.nat_lt.decide).to₂.comp xc (Computable.const N)
  have data := (boundedTable A.answer N).to_comp.comp xc
  have routine : Computable₂ finish := by
    apply (Computable.cond small data (A.effective.comp Computable.snd xc)).of_eq
    rintro ⟨u,s⟩
    by_cases h : u.unpair.1 < N <;> simp [xOf,finish,h]
  let p (u : ℕ) : Part ℕ := (firstMatch B u).map (finish u)
  have code : Partrec p := (firstMatch_partrec B).map routine
  refine ⟨p,code,fun x => ?_⟩
  have hs := firstMatch_correct B x
  apply (Part.mem_map_iff _).mpr
  refine ⟨_,hs,?_⟩
  by_cases h : x<N
  · simp [finish,h]
  · simp [finish,h,A.final_at (bound x (by omega)) x le_rfl]

/-- Strong settling domination gives the stated bound x on the largest input
queried and hence genuine Mathlib Turing reducibility on characteristic functions. -/
theorem strong_imp_reducible (A B : Enumeration) (h : Strong A B) :
    IdentityUse A.answer B.answer ∧ (A.answer : ℕ →. ℕ) ≤ᵀ (B.answer : ℕ →. ℕ) := by
  have dom := (h id id Computable.id Computable.id).mono (fun x hx => Nat.le_of_lt hx)
  have r := reduction_of_eventual A B dom
  exact ⟨r,r.turing⟩

end StrongSettling

end

section
open Filter
open Nat.Partrec.Code
open scoped Computability
namespace StrongSettling

abbrev Program := Nat.Partrec.Code

/-- The interpreter is allowed exactly the final settling modulus as its fuel. -/
def Eligible (D : Enumeration) (c : Program) (x : ℕ) : Prop := (evaln (D.modulus x) c x).isSome

noncomputable def runningTime (c : Program) : ℕ →. ℕ :=
  fun x => Nat.rfind fun k => Part.some ((evaln k c x).isSome)

theorem runningTime_partrec (c : Program) : Partrec (runningTime c) := by
  apply Partrec.rfind
  exact (Primrec.option_isSome.to_comp.comp (primrec_evaln.to_comp.comp
    ((Computable.snd.pair (Computable.const c)).pair Computable.fst))).partrec.to₂

theorem total_time {c : Program} (total : ∀ x, (eval c x).Dom) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ x, (evaln (t x) c x).isSome := by
  classical
  have existsTime (x : ℕ) : ∃ k, (evaln k c x).isSome := by
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (total x)
    obtain ⟨k,hk⟩ := evaln_complete.mp hy
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨y,hk⟩⟩
  let t (x : ℕ) := Nat.find (existsTime x)
  have halt (x : ℕ) : (evaln (t x) c x).isSome := Nat.find_spec (existsTime x)
  refine ⟨t,(runningTime_partrec c).of_eq_tot (fun x => ?_),halt⟩
  apply Nat.mem_rfind.mpr
  constructor
  · exact Part.mem_some_iff.mpr (halt x).symm
  · intro k hk
    apply Part.mem_some_iff.mpr
    have n : ¬(evaln k c x).isSome := Nat.find_min (existsTime x) hk
    cases e : (evaln k c x).isSome <;> simp_all

/-- Dominating the running-time function recognizes all sufficiently late
computations of every total partial-recursive program. -/
theorem eventually_eligible (D : Enumeration)
    (dominant : ∀ f : ℕ → ℕ, Computable f → ∀ᶠ x in atTop, f x ≤ D.modulus x)
    (c : Program) (total : ∀ x, (eval c x).Dom) : ∀ᶠ x in atTop, Eligible D c x := by
  obtain ⟨t,ht,h⟩ := total_time total
  apply (dominant t ht).mono
  intro x bound
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (h x)
  exact Option.isSome_iff_exists.mpr ⟨v,evaln_mono bound hv⟩

/-- A computation with enough fuel returns exactly its genuine, unbounded
interpreter value. This includes programs which are partial on other inputs. -/
theorem eligibility_sound (D : Enumeration) (c : Program) (x v : ℕ)
    (h : v ∈ evaln (D.modulus x) c x) : v ∈ eval c x := evaln_sound h

end StrongSettling

end

section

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

end

section

namespace StrongSettling

namespace Universal

abbrev Table := ℕ × List Bool

def period (a : Table) := a.1+1
def accepts (a : Table) (z : ℕ) := a.2.getD (z % period a) false
def table (n : ℕ) : Table := (Encodable.decode (α:=Table) n).getD (0,[])

def checkAll (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive:=fun _ => Bool) (p 0) (fun i prev => prev && p (i+1)) n

theorem checkAll_eq (p : ℕ → Bool) (n : ℕ) : checkAll p n = allThrough p n := by
  induction n with | zero => rfl | succ i ih => exact congrArg (· && p (i+1)) ih

def contained (a b : Table) := checkAll (fun z => !(accepts a z) || accepts b z) (period a*period b)
def strict (x y : ℕ) := contained (table x) (table y) && !(contained (table y) (table x))

theorem contained_iff (a b : Table) : contained a b ↔ ∀ z, accepts a z → accepts b z := by
  rw [contained,checkAll_eq,allThrough_iff]
  constructor
  · intro h z
    let r := z % (period a*period b)
    have pos : 0<period a*period b := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hit := h r (Nat.mod_lt _ pos).le
    have eq1 : accepts a r=accepts a z := by
      unfold accepts r
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]
    have eq2 : accepts b r=accepts b z := by
      unfold accepts r
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left ..)]
    rw [eq1,eq2] at hit
    cases ca : accepts a z <;> cases cb : accepts b z <;> simp_all
  · intro h z _
    cases ca : accepts a z with
    | false => simp
    | true => simp [h z ca]

theorem strict_trans {a b c} (h : strict a b) (g : strict b c) : strict a c := by
  simp only [strict,Bool.and_eq_true,Bool.not_eq_true'] at *
  have trans {p q r} (hp : contained p q) (hq : contained q r) : contained p r :=
    (contained_iff ..).mpr fun z x => (contained_iff ..).mp hq z ((contained_iff ..).mp hp z x)
  refine ⟨trans h.1 g.1,?_⟩
  cases e : contained (table c) (table a) with
  | false => rfl
  | true => have no := trans e h.1; simp [no] at g

theorem strict_irrefl (a) : strict a a = false := by simp [strict]

theorem allThrough_effective {α : Type*} [Primcodable α] (p : α → ℕ → Bool) (cp : Computable₂ p)
    (b : α → ℕ) (cb : Computable b) : Computable fun x => allThrough (p x) (b x) := by
  let both := (Primrec.to_comp (Primrec.dom_bool₂ (· && ·))).to₂
  refine (Computable.nat_rec cb (cp.comp Computable.id (Computable.const 0))
    (both.comp (Computable.snd.comp Computable.snd)
      (cp.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro a; generalize b a = n
  induction n with | zero => rfl | succ n ih => exact congrArg (· && p a (n+1)) ih

theorem strict_computable : Computable₂ strict := by
  have dec : Computable table := (Primrec.option_getD.comp Primrec.decode (Primrec.const (0,[]))).to_comp
  have per : Computable period := Computable.succ.comp Computable.fst
  have acc : Computable₂ accepts :=
    ((Primrec.list_getD false).to_comp.to₂.comp
      (Computable.snd.comp Computable.fst) (Primrec.nat_mod.to_comp.to₂.comp Computable.snd (per.comp Computable.fst))).to₂
  have part : Computable₂ contained := by
    unfold contained
    simp_rw [checkAll_eq]
    apply allThrough_effective
    · have a := acc.comp (Computable.fst.comp (Computable.fst (α:=Table × Table) (β:=ℕ))) Computable.snd
      have b := acc.comp (Computable.snd.comp (Computable.fst (α:=Table × Table) (β:=ℕ))) Computable.snd
      exact ((Primrec.dom_bool₂ (fun x y => !x || y)).to_comp.to₂.comp a b).to₂
    · exact (Primrec.nat_mul.to_comp.to₂.comp (per.comp Computable.fst) (per.comp Computable.snd))
  have a := part.comp (dec.comp (Computable.fst (α:=ℕ) (β:=ℕ))) (dec.comp Computable.snd)
  have b := part.comp (dec.comp (Computable.snd (α:=ℕ) (β:=ℕ))) (dec.comp Computable.fst)
  exact ((Primrec.dom_bool₂ (fun x y => x && !y)).to_comp.to₂.comp a b).to₂

end Universal
end StrongSettling

end

section

namespace StrongSettling.Universal

/-- On seeing point n, extend the previously chosen upper set. Earlier
comparabilities force membership or nonmembership. A free choice reads bit n. -/
def assigned (r : ℕ → ℕ → Prop) (z : ℕ) (n : ℕ) : Prop :=
  (∃ i : Fin n, r i n ∧ assigned r z i.val) ∨
  (z.testBit n ∧ ∀ j : Fin n, r n j → assigned r z j.val)
termination_by n

theorem consistent {r : ℕ → ℕ → Prop} (trans : ∀ {a b c}, r a b → r b c → r a c)
    (z m : ℕ) : ∀ i<m, ∀ j<m, r i j → assigned r z i → assigned r z j := by
  induction m with
  | zero => simp
  | succ n ih =>
    intro i hi j hj rel hit
    by_cases je : j=n
    · subst j
      by_cases ie : i=n
      · simpa [ie] using hit
      · rw [assigned]
        exact Or.inl ⟨⟨i,by omega⟩,rel,hit⟩
    · by_cases ie : i=n
      · subst i
        rw [assigned] at hit
        rcases hit with ⟨k,rk,yes⟩ | ⟨_,next⟩
        · exact ih _ k.isLt _ (by omega) (trans rk rel) yes
        · exact next ⟨j,by omega⟩ rel
      · exact ih _ (by omega) _ (by omega) rel hit

theorem agree {r : ℕ → ℕ → Prop} {z w : ℕ} (n : ℕ)
    (h : ∀ i≤n, z.testBit i=w.testBit i) : assigned r z n ↔ assigned r w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [assigned,assigned]
    have prior (i : Fin n) : assigned r z i ↔ assigned r w i :=
      ih i i.isLt fun k hk => h _ (hk.trans i.isLt.le)
    simp only [prior,h n le_rfl]

def pack : ℕ → (ℕ → Bool) → ℕ
  | 0,_ => 0
  | n+1,f => Nat.bit (f 0) (pack n fun i => f (i+1))

theorem pack_bit (n) (f : ℕ → Bool) (i : ℕ) (hi : i<n) : (pack n f).testBit i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => apply Nat.testBit_bit_zero
    | succ i => rw [pack,Nat.testBit_bit_succ,ih _ _ (by omega)]

theorem realize_upper {r : ℕ → ℕ → Prop} {U : ℕ → Prop}
    (up : ∀ {i j}, r i j → U i → U j) (k : ℕ) :
    ∃ z, ∀ n≤k, assigned r z n ↔ U n := by
  classical
  let z := pack (k+1) (fun i => decide (U i))
  have bit (n) (hn : n≤k) : z.testBit n ↔ U n := by
    rw [show z.testBit n=decide (U n) from pack_bit _ _ _ (by omega),decide_eq_true_eq]
  refine ⟨z,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [assigned]
    constructor
    · rintro (⟨i,hrel,hmem⟩|⟨hbit,_⟩)
      · exact up hrel ((ih _ i.isLt (i.isLt.le.trans hn)).mp hmem)
      · exact (bit _ hn).mp hbit
    · intro h
      exact Or.inr ⟨(bit _ hn).mpr h,fun j rel => (ih _ j.isLt (j.isLt.le.trans hn)).mpr (up rel h)⟩

noncomputable def represent (r : ℕ → ℕ → Prop) (n : ℕ) : Table := by
  classical exact (2^(n+1)-1,List.ofFn (fun i : Fin (2^(n+1)) => decide (assigned r i.val n)))

theorem accepts_represent (r : ℕ → ℕ → Prop) (n z : ℕ) : accepts (represent r n) z ↔ assigned r z n := by
  classical
  have per : period (represent r n)=2^(n+1) := Nat.sub_add_cancel Nat.one_le_two_pow
  unfold accepts
  rw [per]
  have small := Nat.mod_lt z (Nat.two_pow_pos (n+1))
  change (List.ofFn (fun i : Fin (2^(n+1)) => decide (assigned r i.val n))).getD (z % 2^(n+1)) false ↔ _
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos small,Option.getD_some,decide_eq_true_eq]
  exact agree _ (fun i hi => by simp [Nat.testBit_mod_two_pow,show i<n+1 by omega])

theorem contained_represent {r : ℕ → ℕ → Prop} (refl : ∀ n,r n n)
    (trans : ∀ {a b c},r a b → r b c → r a c) (i j) :
    contained (represent r i) (represent r j) ↔ r i j := by
  rw [contained_iff]
  simp only [accepts_represent]
  constructor
  · intro imp
    obtain ⟨z,h⟩ := realize_upper (r:=r) (U:=r i) (fun h1 h2 => trans h2 h1) (max i j)
    exact (h _ (le_max_right ..)).mp (imp z ((h _ (le_max_left ..)).mpr (refl i)))
  · intro rel z hit
    exact consistent (r:=r) trans z (max i j+1) i (by omega) j (by omega) rel hit

/-- A single computable strict partial order on the natural numbers contains
a full induced copy of every countable partial order, including noncomputably
presented orders. The embedding itself need not be computable. -/
theorem computable_universal (α : Type*) [PartialOrder α] [Countable α] :
    Computable₂ strict ∧ (∀ a, strict a a = false) ∧
      (∀ a b c, strict a b → strict b c → strict a c) ∧
      ∃ f : α → ℕ, Function.Injective f ∧ ∀ a b, a<b ↔ strict (f a) (f b) := by
  classical
  refine ⟨strict_computable,strict_irrefl,fun _ _ _ => strict_trans,?_⟩
  cases isEmpty_or_nonempty α with
  | inl empty => letI := empty; exact ⟨fun a => isEmptyElim a,fun a => isEmptyElim a,fun a => isEmptyElim a⟩
  | inr non =>
    letI := non
    obtain ⟨s,hs⟩ := exists_surjective_nat α
    choose p hp using hs
    let r (i j : ℕ) := s i ≤ s j
    let f (a : α) := Encodable.encode (represent r (p a))
    have tab (a) : table (f a) = represent r (p a) := by simp [f,table]
    have incl (a b : α) : contained (table (f a)) (table (f b)) ↔ a≤b := by
      rw [tab,tab,contained_represent (r:=r) (fun _ => le_rfl) (fun h₁ h₂ => le_trans h₁ h₂)]
      simp [r,hp]
    refine ⟨f,?_,?_⟩
    · intro a b h
      apply le_antisymm
      · apply (incl a b).mp
        rw [h]; exact (incl b b).mpr le_rfl
      · apply (incl b a).mp
        rw [h]; exact (incl b b).mpr le_rfl
    · intro a b
      change a<b ↔ (contained (table (f a)) (table (f b)) && !contained (table (f b)) (table (f a))) = true
      rw [Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,incl,incl,lt_iff_le_not_ge]

end StrongSettling.Universal

end

section
open Finset
namespace StrongSettling

/-- At level L only rows 0 through L occur. Values of the Boolean relation
outside that finite set are irrelevant to the allocation. -/
structure LocalOrders where
  lt : ℕ → ℕ → ℕ → Bool
  trans : ∀ l {p q r}, lt l p q → lt l q r → lt l p r
  irrefl : ∀ l p, lt l p p = false

namespace LocalOrders

abbrev Block := ℕ × ℕ

def lower (O : LocalOrders) (l p : ℕ) := (range (l+1)).filter (fun q => O.lt l q p)

def rank (O : LocalOrders) (l p : ℕ) := (O.lower l p).card

theorem rank_le (O : LocalOrders) (l p : ℕ) : O.rank l p ≤ l+1 := by
  simpa only [rank,lower,card_range] using card_le_card (filter_subset (fun q => O.lt l q p) (range (l+1)))

theorem rank_lt (O : LocalOrders) {l p q : ℕ} (row : p≤l) (h : O.lt l p q) : O.rank l p < O.rank l q := by
  have sub : O.lower l p ⊆ O.lower l q := by
    intro x hx
    obtain ⟨hx,lt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,O.trans l lt h⟩
  apply card_lt_card
  apply ssubset_of_subset_of_ne sub
  intro same
  have mem : p ∈ O.lower l q := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  rw [← same] at mem
  have loop := (mem_filter.mp mem).2
  simp [O.irrefl] at loop

/-- Blocks whose signals may move the indicated block (level, row). -/
def sources (O : LocalOrders) (b : Block) : Finset Block :=
  ((range (b.1+1)) ×ˢ (range (b.1+1))).filter fun a =>
    0<a.1 ∧ b.2≤a.1 ∧ a.2≤a.1 ∧ O.lt a.1 b.2 a.2

/-- Blocks that may still contribute a later low entry after a final signal.
The signal acts at level k+1, and only blocks at levels at most k remain. -/
def earlier (O : LocalOrders) (b : Block) : Finset Block :=
  ((range (b.1+1)) ×ˢ (range (b.1+1))).filter fun a =>
    a.2≤a.1 ∧ O.lt (b.1+1) a.2 b.2

def priority (l i : ℕ) := (l+2)^2+i

private theorem priority_level {a b i j : ℕ} (h : a<b) (bound : i≤a+2) :
    priority a i < priority b j := by
  have next : (a+3)^2 ≤ (b+2)^2 := Nat.pow_le_pow_left (by omega) 2
  unfold priority
  nlinarith

def versionIndex (O : LocalOrders) (b : Block) :=
  priority b.1 (b.1+1-O.rank b.1 b.2)

theorem version_before (O : LocalOrders) {a b : Block} (h : a ∈ O.sources b) :
    O.versionIndex a < O.versionIndex b := by
  obtain ⟨ha,_,hp,_,edge⟩ := mem_filter.mp h
  have le : a.1≤b.1 := by exact Nat.le_of_lt_succ (mem_range.mp (mem_product.mp ha).1)
  rcases le.lt_or_eq with small|eq
  · exact priority_level small (by omega)
  · have strict := O.rank_lt hp edge
    have bound := O.rank_le a.1 a.2
    unfold versionIndex priority
    rw [← eq]
    omega

def capacityIndex (O : LocalOrders) (b : Block) :=
  priority b.1 (O.rank (b.1+1) b.2)

theorem capacity_before (O : LocalOrders) {a b : Block} (h : a ∈ O.earlier b) :
    O.capacityIndex a < O.capacityIndex b := by
  obtain ⟨ha,ar,edge⟩ := mem_filter.mp h
  have le : a.1≤b.1 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp ha).1)
  rcases le.lt_or_eq with small|eq
  · exact priority_level small (O.rank_le ..)
  · have strict := O.rank_lt (show a.2≤b.1+1 by omega) edge
    unfold capacityIndex priority
    rw [eq]
    omega

/-- The initial version plus one possible move for every distinct signal at
every version of a source block. The recursion visits earlier levels first
and the reverse local order within a level. -/
def versions (O : LocalOrders) (b : Block) : ℕ :=
  1 + ∑ a ∈ (O.sources b).attach, (a.val.1+1)*O.versions a.val
termination_by O.versionIndex b
decreasing_by exact O.version_before a.property

/-- A finite pool of physical response slots. Within a level its recursion
uses the forward order at the next level. -/
def capacity (O : LocalOrders) (b : Block) : ℕ :=
  (b.1+2)^2 * O.versions (b.1+1,b.2) *
    (1 + ∑ a ∈ (O.earlier b).attach, (O.capacity a.val+O.versions a.val+1))
termination_by O.capacityIndex b
decreasing_by exact O.capacity_before a.property

/-- The formula protects every finite execution whose event counts obey the
local allocation rules. In particular, the distinct requested responses can
never exceed the initially reserved capacity. -/
theorem allocation (O : LocalOrders) (v sig req ent : Block → ℕ)
    (moves : ∀ b, v b ≤ 1 + ∑ a ∈ (O.sources b).attach, sig a.val)
    (once : ∀ a, sig a ≤ (a.1+1)*v a)
    (entries : ∀ a, ent a ≤ req a + v a + 1)
    (requests : ∀ b, req b ≤ (b.1+2) * sig (b.1+1,b.2) *
      (1+ ∑ a ∈ (O.earlier b).attach, ent a.val)) :
    (∀ b, v b ≤ O.versions b) ∧ ∀ b, req b ≤ O.capacity b := by
  have ver (b : Block) : v b ≤ O.versions b := by
    induction b using (measure O.versionIndex).wf.induction with
    | h b ih =>
      rw [versions]
      apply (moves b).trans
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro a _
      exact (once _).trans (Nat.mul_le_mul_left _ (ih _ (O.version_before a.property)))
  refine ⟨ver,fun b => ?_⟩
  induction b using (measure O.capacityIndex).wf.induction with
  | h b ih =>
    rw [capacity]
    apply (requests b).trans
    apply Nat.mul_le_mul
    · have bound := (once (b.1+1,b.2)).trans (Nat.mul_le_mul_left _ (ver _))
      simpa only [sq,Nat.mul_assoc] using Nat.mul_le_mul_left (b.1+2) bound
    · apply Nat.add_le_add_left
      apply sum_le_sum
      intro a _
      exact (entries a.val).trans (by have hc := ih _ (O.capacity_before a.property); have hv := ver a.val; omega)

end LocalOrders
end StrongSettling

end

section

open Filter Finset

namespace StrongSettling.Universal

/-- The reflexive closure of the computable universal strict order. -/
def weak (a b : ℕ) : Bool := a == b || strict a b

theorem weak_iff {a b} : weak a b ↔ a=b ∨ strict a b := by simp [weak]

theorem weak_strict {a b c} (h : weak a b) (g : strict b c) : strict a c := by
  rcases weak_iff.mp h with rfl|h
  · exact g
  · exact strict_trans h g

theorem strict_weak {a b c} (h : strict a b) (g : weak b c) : strict a c := by
  rcases weak_iff.mp g with rfl|g
  · exact h
  · exact strict_trans h g

theorem weak_trans {a b c} (h : weak a b) (g : weak b c) : weak a c := by
  rcases weak_iff.mp h with rfl|h
  · exact g
  · exact weak_iff.mpr (Or.inr (strict_weak h g))

def insertOrder (a b x y : ℕ) : Bool := strict x y || (!weak b a && weak x a && weak b y)

theorem insert_iff {a b x y} : insertOrder a b x y ↔ strict x y ∨
    ¬weak b a ∧ weak x a ∧ weak b y := by
  simp [insertOrder,and_assoc]

theorem inserted_trans {a b x y z} (h : insertOrder a b x y) (g : insertOrder a b y z) :
    insertOrder a b x z := by
  apply insert_iff.mpr
  rcases insert_iff.mp h with h|⟨no,xle,byy⟩ <;> rcases insert_iff.mp g with g|⟨no',yle,bz⟩
  · exact Or.inl (strict_trans h g)
  · exact Or.inr ⟨no',weak_iff.mpr (Or.inr (strict_weak h yle)),bz⟩
  · exact Or.inr ⟨no,xle,weak_iff.mpr (Or.inr (weak_strict byy g))⟩
  · exact Or.inr ⟨no,xle,bz⟩

theorem inserted_irrefl (a b x) : insertOrder a b x x = false := by
  cases h : insertOrder a b x x with
  | false => rfl
  | true =>
    rcases insert_iff.mp h with h|⟨no,xa,bx⟩
    · simp [strict_irrefl] at h
    · exact (no (weak_trans bx xa)).elim

def pushed : LocalOrders where
  lt l := insertOrder l.unpair.1.unpair.1 l.unpair.1.unpair.2
  trans _ := inserted_trans
  irrefl _ := inserted_irrefl _ _

theorem pushed_effective :
    Computable fun z : ℕ × (ℕ × ℕ) => pushed.lt z.1 z.2.1 z.2.2 := by
  let pair := Computable.unpair.comp (Computable.fst.comp (Computable.unpair.comp (Computable.fst (α:=ℕ) (β:=ℕ×ℕ))))
  let a := Computable.fst.comp pair
  let b := Computable.snd.comp pair
  let x := Computable.fst.comp (Computable.snd (α:=ℕ) (β:=ℕ×ℕ))
  let y := Computable.snd.comp (Computable.snd (α:=ℕ) (β:=ℕ×ℕ))
  have w : Computable₂ weak := ((Primrec.dom_bool₂ (· || ·)).to_comp.to₂.comp
    Primrec.eq.decide.to_comp strict_computable).to₂
  let and := (Primrec.dom_bool₂ (· && ·)).to_comp.to₂
  let or := (Primrec.dom_bool₂ (· || ·)).to_comp.to₂
  exact or.comp (strict_computable.comp x y) (and.comp (and.comp
    ((Primrec.dom_bool (!·)).to_comp.comp (w.comp b a)) (w.comp x a)) (w.comp b y))

def countBefore (l x n : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i v => v+(insertOrder l.unpair.1.unpair.1 l.unpair.1.unpair.2 i x).toNat) n

theorem count_eq (l x n) : countBefore l x n = ((range n).filter (fun i => pushed.lt l i x)).card := by
  induction n with
  | zero => simp [countBefore]
  | succ n ih =>
    change countBefore l x n + (pushed.lt l n x).toNat = _
    rw [ih,range_add_one,filter_insert]
    cases h : pushed.lt l n x <;> simp [h]

def score (l x : ℕ) := countBefore l x (l+1)

theorem score_eq (l x) : score l x = pushed.rank l x := count_eq .. 

def ordered (l x y : ℕ) : Bool := decide (score l x < score l y ∨ score l x = score l y ∧ x<y)

theorem ordered_extends (l) {x y} (xl : x≤l) (h : pushed.lt l x y) : ordered l x y := by
  apply decide_eq_true
  exact Or.inl (by rw [score_eq,score_eq]; exact pushed.rank_lt xl h)

def scheduled : LocalOrders where
  lt := ordered
  trans _ := by simp only [ordered,decide_eq_true_eq]; omega
  irrefl _ _ := by simp [ordered]

theorem scheduled_total (l x y) (ne : x≠y) : ordered l x y ∨ ordered l y x := by
  simp only [scheduled,ordered,decide_eq_true_eq]; omega

theorem scheduled_effective : Computable fun z : ℕ × (ℕ × ℕ) => ordered z.1 z.2.1 z.2.2 := by
  have sc : Computable₂ score := by
    let x := (Computable.snd.comp (Computable.fst (α:=ℕ×ℕ) (β:=ℕ×ℕ)))
    let l := (Computable.fst.comp (Computable.fst (α:=ℕ×ℕ) (β:=ℕ×ℕ)))
    let n := (Computable.fst.comp (Computable.snd (α:=ℕ×ℕ) (β:=ℕ×ℕ)))
    let v := (Computable.snd.comp (Computable.snd (α:=ℕ×ℕ) (β:=ℕ×ℕ)))
    have update := Primrec.nat_add.to_comp.to₂.comp v
      ((Primrec.dom_bool Bool.toNat).to_comp.comp (pushed_effective.comp (l.pair (n.pair x))))
    apply (Computable.nat_rec (Computable.succ.comp Computable.fst) (Computable.const 0) update.to₂).of_eq
    rintro ⟨l,x⟩
    change Nat.rec (motive:=fun _ => ℕ) 0 (fun n v => v+(pushed.lt l n x).toNat) (l+1) = countBefore l x (l+1)
    generalize l+1 = m
    induction m with | zero => rfl | succ k ih => exact congrArg (· + _) ih
  let x := Computable.fst.comp (Computable.snd (α:=ℕ) (β:=ℕ×ℕ))
  let y := Computable.snd.comp (Computable.snd (α:=ℕ) (β:=ℕ×ℕ))
  let sx := sc.comp Computable.fst x
  let sy := sc.comp Computable.fst y
  have lc := Primrec.nat_lt.decide.to_comp.to₂
  have eq : Computable₂ (fun a b : ℕ => decide (a=b)) := Primrec.eq.decide.to_comp.to₂
  exact ((Primrec.dom_bool₂ (· || ·)).to_comp.to₂.comp (lc.comp sx sy)
    ((Primrec.dom_bool₂ (· && ·)).to_comp.to₂.comp (eq.comp sx sy) (lc.comp x y))).of_eq
    (fun z => by simp [scheduled,ordered,Bool.decide_or,Bool.decide_and])

theorem preserve {x y} (h : strict x y) : ∀ᶠ l in atTop, ordered l x y :=
  (eventually_ge_atTop x).mono (fun l xl => ordered_extends l xl (insert_iff.mpr (Or.inl h)))

theorem reverse_often {x y} (h : ¬weak x y) : ∃ᶠ l in atTop, ordered l y x := by
  apply frequently_atTop.mpr
  intro N
  let p := Nat.pair y x
  let l := Nat.pair p (max N y)
  have large : max N y ≤ l := Nat.right_le_pair .. 
  refine ⟨l,(le_max_left ..).trans large,ordered_extends _ ((le_max_right ..).trans large) ?_⟩
  change insertOrder l.unpair.1.unpair.1 l.unpair.1.unpair.2 y x
  simp only [l,p,Nat.unpair_pair]
  exact insert_iff.mpr (Or.inr ⟨h,weak_iff.mpr (Or.inl rfl),weak_iff.mpr (Or.inl rfl)⟩)

end StrongSettling.Universal

end

section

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

end

section

open Nat.Partrec.Code
namespace StrongSettling
open Enumeration

private theorem later_entry (D : Enumeration) (x t : ℕ) :
    t < D.modulus x ↔ ∃ i ≤ x, ∃ s, D.read t i < D.read s i := by
  constructor
  · intro ht
    by_contra! h
    apply ht.not_ge
    apply (D.modulus_le_iff x t).mpr
    intro i hi
    obtain ⟨s,hs⟩ := D.attains i
    exact le_antisymm (D.read_le _ _) (hs ▸ h i hi s)
  · rintro ⟨i,hi,s,h⟩
    by_contra! low
    rw [D.final_at low i hi] at h
    exact h.not_ge (D.read_le s i)

private def witness (D : Enumeration) (c : Program) (x w : ℕ) : Bool :=
  let t := w.unpair.1
  let i := w.unpair.2.unpair.1
  let s := w.unpair.2.unpair.2
  (evaln (t+1) c x).isSome && decide (i ≤ x) && decide (D.read t i < D.read s i)

private theorem exists_witness (D : Enumeration) (c : Program) (x : ℕ) :
    (∃ w, witness D c x w = true) ↔ Eligible D c x := by
  constructor
  · rintro ⟨w,hw⟩
    rw [witness] at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hw.1.1
    have lt := (later_entry D x w.unpair.1).mpr ⟨_,hw.1.2,_,hw.2⟩
    exact Option.isSome_iff_exists.mpr ⟨v,evaln_mono lt hv⟩
  · intro h
    change (evaln (D.modulus x) c x).isSome at h
    cases eq : D.modulus x with
    | zero => simp [eq,evaln] at h
    | succ t =>
      have lt : t < D.modulus x := by omega
      obtain ⟨i,hi,s,later⟩ := (later_entry D x t).mp lt
      use Nat.pair t (Nat.pair i s)
      simpa [witness,hi,later,eq] using h

/-- Eligibility can be recognized by an ordinary computably enumerable search
on the program and input jointly; the final modulus is not an input to it. -/
theorem eligibility_re (D : Enumeration) : REPred fun p : Program × ℕ => Eligible D p.1 p.2 := by
  let U := (Program × ℕ) × ℕ
  have p : Computable (fun a : U => a.1.1) := Computable.fst.comp Computable.fst
  have x : Computable (fun a : U => a.1.2) := Computable.snd.comp Computable.fst
  have u : Computable (fun a : U => a.2.unpair) := Computable.unpair.comp Computable.snd
  have t := Computable.fst.comp u
  have v := Computable.unpair.comp (Computable.snd.comp u)
  have i := Computable.fst.comp v
  have s := Computable.snd.comp v
  have sim := Primrec.option_isSome.to_comp.comp (primrec_evaln.to_comp.comp (((Computable.succ.comp t).pair p).pair x))
  have le := (Primrec.to_comp Primrec.nat_le.decide).to₂.comp i x
  have lt := (Primrec.to_comp Primrec.nat_lt.decide).to₂.comp (D.effective.comp t i) (D.effective.comp s i)
  have both : Computable₂ (· && ·) := (Primrec.to_comp (Primrec.dom_bool₂ (· && ·))).to₂
  have check : Computable (fun a : U => witness D a.1.1 a.1.2 a.2) := both.comp (both.comp sim le) lt
  have search := Partrec.rfind check.partrec.to₂
  apply search.dom_re.of_eq
  intro a
  rw [← exists_witness D a.1 a.2]
  constructor
  · intro h
    obtain ⟨k,hk,_⟩ := Nat.rfind_dom.mp h
    exact ⟨k,(Part.mem_some_iff.mp hk).symm⟩
  · rintro ⟨k,hk⟩
    exact Nat.rfind_dom.mpr ⟨k, Part.mem_some_iff.mpr hk.symm, fun {_} _ => trivial⟩

/-- Access to the characteristic oracle through x decides success as well as
failure of the bounded computation, even when the original program diverges. -/
theorem eligibility_decided (D : Enumeration) (c : Program) :
    IdentityUse (fun x => (evaln (D.modulus x) c x).isSome.toNat) D.answer := by
  let inspect (p s : ℕ) := (evaln s c p.unpair.1).isSome.toNat
  have routine : Computable₂ inspect :=
    (Primrec.to_comp (Primrec.dom_bool Bool.toNat)).comp₂
      ((Primrec.option_isSome.to_comp.comp (primrec_evaln.to_comp.comp
       ((Computable.snd.pair (Computable.const c)).pair (Computable.fst.comp (Computable.unpair.comp Computable.fst))))).to₂)
  let p (u : ℕ) := (firstMatch D u).map (inspect u)
  refine ⟨p,(firstMatch_partrec D).map routine,fun x => ?_⟩
  exact (Part.mem_map_iff _).mpr ⟨_,firstMatch_correct D x, by simp [inspect]⟩

end StrongSettling

end

section

open Nat.Partrec.Code
open Filter
namespace StrongSettling

/-- The input program must halt on every earlier input before this sum returns. -/
def prefixSum (c : Program) : ℕ →. ℕ
  | 0 => eval c 0
  | n+1 => (prefixSum c n).bind fun a => (eval c (n+1)).map fun b => a+b

def envelope (c : Program) (n : ℕ) : Part ℕ := (prefixSum c n).map fun s => n+1+s

private theorem sum_partrec : Partrec₂ prefixSum := by
  let U := (Program × ℕ) × (ℕ × ℕ)
  have step : Partrec fun q : U => (eval q.1.1 (q.2.1+1)).map (fun z => q.2.2+z) := by
    apply (eval_part.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd))).map
    exact ((Primrec.to_comp Primrec.nat_add).to₂.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂
  have s := Partrec.nat_rec (α := Program × ℕ) Computable.snd
    (eval_part.comp Computable.fst (Computable.const 0)) step.to₂
  refine s.of_eq ?_
  rintro ⟨c,n⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun v : Part ℕ => v.bind fun a => (eval c (n+1)).map fun b => a+b) ih

theorem envelope_partrec : Partrec₂ envelope := by
  apply sum_partrec.map
  exact ((Primrec.to_comp Primrec.nat_add).to₂.comp
    (Computable.succ.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂

/-- There is one computable list of programs for the envelopes. -/
theorem envelope_compiler : ∃ e : Program → Program, Computable e ∧
    ∀ c x, eval (e c) x = envelope c x := by
  let fn (i x : ℕ) := envelope (Denumerable.ofNat Program i) x
  have dec : Partrec₂ fn := (envelope_partrec.comp ((Computable.ofNat Program).comp Computable.fst) Computable.snd).to₂
  obtain ⟨m,hm⟩ := exists_code.mp (Partrec₂.unpaired'.mpr dec)
  refine ⟨fun c => curry m (Encodable.encode c),
    (primrec₂_curry.comp (Primrec.const m) Primrec.encode).to_comp,fun c x => ?_⟩
  rw [eval_curry,hm]
  simp [Nat.unpaired,fn]

private theorem larger_sum {c : Program} {n j v : ℕ} (h : v ∈ prefixSum c n) (below : j ≤ n) :
    ∃ u ∈ prefixSum c j, u ≤ v := by
  induction n generalizing v with
  | zero =>
    obtain rfl : j=0 := by omega
    exact ⟨_,h,le_rfl⟩
  | succ n ih =>
    by_cases eq : j=n+1
    · subst j; exact ⟨_,h,le_rfl⟩
    obtain ⟨a,ha,hv⟩ := Part.mem_bind_iff.mp h
    obtain ⟨b,_,rfl⟩ := (Part.mem_map_iff _).mp hv
    obtain ⟨u,hu,le⟩ := ih ha (by omega)
    exact ⟨u,hu,by omega⟩

/-- Every value at a larger input forces convergence at every smaller one,
and the output strictly increases between any two different inputs. -/
theorem envelope_initial {c : Program} {n m v : ℕ} (h : v ∈ envelope c n) (lt : m<n) :
    ∃ u ∈ envelope c m, u < v := by
  obtain ⟨a,ha,rfl⟩ := (Part.mem_map_iff _).mp h
  obtain ⟨b,hb,le⟩ := larger_sum ha lt.le
  exact ⟨_,(Part.mem_map_iff _).mpr ⟨b,hb,rfl⟩,by omega⟩

private theorem total_sum {c : Program} (h : ∀ x, (eval c x).Dom) (n : ℕ) :
    ∃ s ∈ prefixSum c n, ∃ v ∈ eval c n, v ≤ s := by
  induction n with
  | zero =>
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (h 0)
    exact ⟨_,hv,_,hv,le_rfl⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (h (n+1))
    obtain ⟨a,ha,-⟩ := ih
    exact ⟨_,Part.mem_bind_iff.mpr ⟨a,ha,(Part.mem_map_iff _).mpr ⟨v,hv,rfl⟩⟩,v,hv,by omega⟩

/-- Total computable functions are pointwise majorized by total members of
the envelope list. Each such member is eventually eligible under a dominant modulus. -/
theorem effective_majorants (D : Enumeration)
    (dom : ∀ f : ℕ → ℕ, Computable f → ∀ᶠ x in atTop, f x ≤ D.modulus x) :
    ∃ e : Program → Program, Computable e ∧
      (∀ c n m v, v ∈ eval (e c) n → m<n → ∃ u ∈ eval (e c) m, u<v) ∧
      ∀ f : ℕ → ℕ, Computable f → ∃ c,
        (∀ x, ∃ v ∈ eval (e c) x, max x (f x)<v) ∧ ∀ᶠ x in atTop, Eligible D (e c) x := by
  obtain ⟨e,eff,ok⟩ := envelope_compiler
  refine ⟨e,eff,fun c n m v h lt => by simpa only [ok] using envelope_initial (ok c n ▸ h) lt,?_⟩
  intro f hf
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  have total (n : ℕ) : (eval c n).Dom := by rw [hc]; trivial
  have positive (n : ℕ) : ∃ v ∈ eval (e c) n, max n (f n)<v := by
    obtain ⟨s,hs,v,hv,le⟩ := total_sum total n
    have eq : v = f n := by rw [hc] at hv; exact Part.mem_some_iff.mp hv
    rw [ok]
    exact ⟨_,(Part.mem_map_iff _).mpr ⟨s,hs,rfl⟩,by omega⟩
  exact ⟨c,positive,eventually_eligible D dom _ (fun n => (positive n).choose_spec.1.1)⟩

end StrongSettling

end

section

open Filter

namespace StrongSettling

namespace Enumeration

/-- A genuine positive entry at a successor stage (stage zero carries no delay). -/
def Entry (E : Enumeration) (t i : ℕ) : Prop := 0 < t ∧ E.read (t-1) i < E.read t i

theorem entry_le_modulus (E : Enumeration) {t i x : ℕ} (h : E.Entry t i) (hi : i≤x) :
    t ≤ E.modulus x := by
  by_contra! lt
  have late : E.modulus x ≤ t-1 := by omega
  exact h.2.not_ge ((E.read_le _ _).trans_eq (E.final_at late i hi).symm)

theorem last_entry (E : Enumeration) {x : ℕ} (pos : 0 < E.modulus x) :
    ∃ i ≤ x, E.Entry (E.modulus x) i := by
  have lower : ¬E.modulus x ≤ E.modulus x-1 := by omega
  rw [E.modulus_le_iff] at lower
  push Not at lower
  obtain ⟨i,hi,unequal⟩ := lower
  refine ⟨i,hi,pos,?_⟩
  rw [E.final_at (x := x) le_rfl i hi]
  exact lt_of_le_of_ne (E.read_le _ _) unequal

end Enumeration

/-- A signal at stage s activates a response in the earlier block of A.
Each later entry in B below its cutoff generates a second kind of request.
Only actual entry stages and positions of the two enumerations occur here. -/
def Responses (A B : Enumeration) (F : ℕ → ℕ) (lo s cutoff : ℕ) : Prop :=
  (∃ t i, i≤lo ∧ F s<t ∧ A.Entry t i) ∧
  ∀ t i, s<t → i≤cutoff → B.Entry t i → ∃ u j, j≤lo ∧ F t<u ∧ A.Entry u j

/-- The domination inequality on the whole interval between successive
final markers, including the case of a last entry after activation. -/
theorem interval_domination (A B : Enumeration) (F G : ℕ → ℕ) (f : Monotone F) (g : Monotone G)
    {lo hi x s cutoff : ℕ} (low : lo≤x) (high : x<hi) (size : G hi ≤ cutoff)
    (responses : Responses A B F lo s cutoff) : F (B.modulus (G x)) < A.modulus x := by
  by_cases early : B.modulus (G x) ≤ s
  · obtain ⟨t,i,whereAt,delay,enters⟩ := responses.1
    exact (lt_of_le_of_lt (f early) delay).trans_le (A.entry_le_modulus enters (whereAt.trans low))
  · have late := Nat.lt_of_not_ge early
    obtain ⟨i,whereAt,enters⟩ := B.last_entry (Nat.zero_lt_of_lt late)
    obtain ⟨u,j,whereNext,delay,respond⟩ := responses.2 _ i late (whereAt.trans ((g high.le).trans size)) enters
    exact delay.trans_le (A.entry_le_modulus respond (whereNext.trans low))

private theorem computable_majorant {f : ℕ → ℕ} (hf : Computable f) :
    ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ i, f i ≤ F i := by
  let F (n : ℕ) := Nat.rec (motive := fun _ => ℕ) (f 0) (fun k z => max z (f (k+1))) n
  have effective : Computable F := Computable.nat_rec Computable.id (Computable.const (f 0))
    (((Primrec.to_comp Primrec.nat_max).to₂.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂)
  exact ⟨F,effective,monotone_nat_of_le_succ (fun _ => le_max_left _ _),fun i => by
    cases i with | zero => exact le_rfl | succ i => exact le_max_right ..⟩

/-- In a given ordered pair of rows, successful response processing at all
sufficiently late levels yields Csima and Shore's full strong comparison. -/
theorem row_comparison (A B : Enumeration) (M : ℕ → ℕ) (grow : StrictMono M)
    (signals : ∀ F G : ℕ → ℕ, Computable F → Computable G → Monotone F → Monotone G →
      ∀ᶠ k in atTop, ∃ s u, G (M (k+1)) ≤ u ∧ Responses A B F (M k) s u) : Strong B A := by
  intro f g hf hg
  obtain ⟨F,cf,mf,bf⟩ := computable_majorant hf
  obtain ⟨G,cg,mg,bg⟩ := computable_majorant hg
  obtain ⟨N,later⟩ := eventually_atTop.mp (signals F G cf cg mf mg)
  apply eventually_atTop.mpr
  refine ⟨M N,fun x hx => ?_⟩
  have stop : ∃ k, x < M k := ⟨x+1,Nat.lt_succ_self x |>.trans_le (grow.id_le _)⟩
  let j := Nat.find stop
  have upper : x<M j := Nat.find_spec stop
  have index : N<j := by
    by_contra! low
    exact upper.not_ge ((grow.monotone low).trans hx)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (n:=j) (by omega)
  rw [hk] at upper
  have lower : M k ≤ x := Nat.le_of_not_gt (Nat.find_min stop (show k<j by omega))
  obtain ⟨s,u,size,valid⟩ := later k (by omega)
  have whole := interval_domination A B F G mf mg lower upper size valid
  exact (bf _).trans_lt ((mf (B.modulus_mono (bg x))).trans_lt whole)

end StrongSettling

end

section
open Nat.Partrec.Code Filter
namespace StrongSettling
open Enumeration

/-- A total computable stage bound for all prefix simulations of size at most
s. If the oracle prefix has changed, its obsolete computation may diverge. -/
private theorem search_bound (A B : Enumeration) (h : ℕ → ℕ) (comp : Computable h) (mono : Monotone h)
    (c : Program) (ok : ∀ i, A.answer i ∈ eval c (Nat.pair i (prefixCode B.answer (h i)))) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ s, s ≤ f s ∧ ready A B h c s (f s) := by
  let test (s t : ℕ) := decide (s ≤ t) && ready A B h c s t
  have effective : Computable₂ test :=
    ((Primrec.to_comp (Primrec.dom_bool₂ (· && ·))).to₂.comp
      (Primrec.to_comp Primrec.nat_le.decide) (ready_computable A B comp c)).to₂
  have finds (s : ℕ) : ∃ t, test s t = true := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp (ready_eventually A B h mono c ok s)
    use max s k
    simp [test,hk _ (le_max_right ..)]
  let f (s : ℕ) := Nat.find (finds s)
  have success (s : ℕ) : test s (f s) = true := Nat.find_spec (finds s)
  have prog := Partrec.rfind effective.partrec.to₂
  refine ⟨f,prog.of_eq_tot (fun s => ?_),fun s => by simpa [test] using success s⟩
  apply Nat.mem_rfind.mpr
  constructor
  · exact Part.mem_some_iff.mpr (success s).symm
  · intro t ht
    apply Part.mem_some_iff.mpr
    have no := Nat.find_min (finds s) ht
    cases e : test s t <;> simp_all

/-- The bounded-use settling lemma used to rule out weak truth-table reductions.
The source oracle has a modulus eventually at least the identity. -/
theorem bounded_use_moduli (A B : Enumeration) (W : BoundedUse A.answer B.answer)
    (late : ∀ᶠ n in atTop, n ≤ B.modulus n) :
    ∃ f h : ℕ → ℕ, Computable f ∧ Computable h ∧ Monotone h ∧
      ∀ᶠ n in atTop, A.modulus n ≤ f (B.modulus (h n)) := by
  obtain ⟨h,hc,hm,hu,c,ok⟩ := W
  obtain ⟨f,fc,search⟩ := search_bound A B h hc hm c ok
  refine ⟨f,h,fc,hc,hm,late.mono (fun n lower => ?_)⟩
  let s := B.modulus (h n)
  have atS : ∀ i ≤ n, prefixCode (B.read s) (h i) = prefixCode B.answer (h i) :=
    fun i hi => (prefix_eq _).mpr (fun j hj => B.final_at le_rfl j (hj.trans (hm hi)))
  have can : n ≤ s := lower.trans (B.modulus_mono (hu n))
  have result := (allThrough_iff _ s).mp (search s).2 n can
  have eq : prefixCode (B.read s) (h n) = prefixCode (B.read (f s)) (h n) :=
    (atS n le_rfl).trans ((prefix_eq _).mpr (B.final_at (search s).1)).symm
  simp only [eq,ne_self_iff_false,decide_false,Bool.false_or] at result
  apply (A.modulus_le_iff n (f s)).mpr
  intro i hi
  have computation := of_decide_eq_true ((allThrough_iff _ n).mp result i hi)
  rw [atS i hi] at computation
  exact Part.mem_unique (evaln_sound computation) (ok i)

/-- Arbitrarily large violations of every computable two-function bound
exclude every weak truth-table reduction of characteristic oracles. -/
theorem no_bounded_use_of_gaps (A B : Enumeration) (late : ∀ᶠ n in atTop, n ≤ B.modulus n)
    (gaps : ∀ f g : ℕ → ℕ, Computable f → Computable g →
      ∃ᶠ n in atTop, f (B.modulus (g n)) < A.modulus n) : ¬BoundedUse A.answer B.answer := by
  intro W
  obtain ⟨f,h,cf,ch,_,upper⟩ := bounded_use_moduli A B W late
  exact (gaps f h cf ch) (upper.mono (fun _ h => Nat.not_lt.mpr h))

end StrongSettling

end

section

open Filter Nat.Partrec.Code
open scoped Computability

namespace StrongSettling

theorem IdentityUse.bounded {a b : ℕ → ℕ} (h : IdentityUse a b) : BoundedUse a b := by
  obtain ⟨p,hp,ok⟩ := h
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hp)
  exact ⟨id,Computable.id,monotone_id,fun _ => le_rfl,c,fun n => by simpa [hc] using ok n⟩

/-- The finite stage conditions needed from the moving-marker realization.
The bounded-use and strong orders themselves do not occur in this hypothesis. -/
def ScheduledResponses (A : ℕ → Enumeration) (M : ℕ → ℕ → ℕ) : Prop :=
  ∀ p q F G, Computable F → Computable G → Monotone F → Monotone G →
    ∀ᶠ k in atTop, Universal.ordered (k+1) q p →
      ∃ s u, G (M p (k+1)) ≤ u ∧ Responses (A p) (A q) F (M p k) s u

theorem scheduled_comparisons {A : ℕ → Enumeration} {M : ℕ → ℕ → ℕ}
    (grow : ∀ p, StrictMono (M p)) (acts : ScheduledResponses A M)
    (late : ∀ p, ∀ᶠ n in atTop, n ≤ (A p).modulus n) {p q : ℕ} (ne : p≠q) :
    (Universal.strict p q ↔ Strong (A p) (A q)) ∧
    (Universal.strict p q ↔ BoundedUse (A p).answer (A q).answer) ∧
    (Universal.strict p q → IdentityUse (A p).answer (A q).answer) := by
  have succT : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    (strictMono_nat_of_lt_succ (f:=fun k : ℕ => k+1) (fun _ => by simp)).tendsto_atTop
  have yes (rel : Universal.strict p q) : Strong (A p) (A q) := by
    apply row_comparison _ _ _ (grow q)
    intro F G cf cg mf mg
    filter_upwards [acts q p F G cf cg mf mg,succT.eventually (Universal.preserve rel)] with k rules comp
    exact rules comp
  have no (rel : ¬Universal.strict p q) : ¬BoundedUse (A p).answer (A q).answer := by
    have no := fun h => (Universal.weak_iff.mp h).elim ne rel
    have rev := Universal.reverse_often no
    apply no_bounded_use_of_gaps _ _ (late q)
    intro f g cf cg
    obtain ⟨F,cF,mF,bF⟩ := monotone_envelope cf
    obtain ⟨G,cG,mG,bG⟩ := monotone_envelope cg
    apply frequently_atTop.mpr
    intro N
    obtain ⟨K,rules⟩ := eventually_atTop.mp (acts p q F G cF cG mF mG)
    obtain ⟨l,large,switch⟩ := frequently_atTop.mp rev (max K N+1)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=l) (by omega)
    obtain ⟨s,u,sz,res⟩ := rules k (by omega) switch
    have gap := interval_domination _ _ _ _ mF mG (le_refl (M p k)) (grow p (Nat.lt_succ_self k)) sz res
    exact ⟨M p k,(show N≤k by omega).trans ((grow p).id_le _),
      (bF _).trans_lt ((mF ((A q).modulus_mono (bG _))).trans_lt gap)⟩
  have pos (rel : Universal.strict p q) := (strong_imp_reducible _ _ (yes rel)).1
  refine ⟨⟨yes,fun h => by by_contra! no'; exact no no' (strong_imp_reducible _ _ h).1.bounded⟩,
    ⟨fun h => (pos h).bounded,fun h => by by_contra! no'; exact no no' h⟩,pos⟩

/-- Every countable order, with one and the same Turing degree throughout
each copy, conditional on realizing the explicit computable schedule by rows
with the stated local responses, dominant times and the prescribed degree. -/
theorem single_degree_from_rows (D : Enumeration) {A : ℕ → Enumeration} {M : ℕ → ℕ → ℕ}
    (grow : ∀ p, StrictMono (M p)) (acts : ScheduledResponses A M)
    (late : ∀ p, ∀ᶠ n in atTop, n ≤ (A p).modulus n)
    (degree : ∀ p, ((A p).answer : ℕ →. ℕ) ≡ᵀ (D.answer : ℕ →. ℕ))
    (α : Type*) [PartialOrder α] [Countable α] :
    ∃ E : α → Enumeration, (∀ a, ((E a).answer : ℕ →. ℕ) ≡ᵀ (D.answer : ℕ →. ℕ)) ∧
      ∀ a b, a≠b → (a<b ↔ Strong (E a) (E b)) ∧
        (a<b ↔ BoundedUse (E a).answer (E b).answer) ∧
        (a<b → IdentityUse (E a).answer (E b).answer) := by
  obtain ⟨_,_,_,f,inj,emb⟩ := Universal.computable_universal α
  refine ⟨fun a => A (f a),fun _ => degree _,?_⟩
  intro a b ne
  obtain ⟨strong,wtt,id⟩ := scheduled_comparisons grow acts late (fun h => ne (inj h))
  exact ⟨(emb ..).trans strong,(emb ..).trans wtt,fun h => id ((emb ..).mp h)⟩

end StrongSettling

end
