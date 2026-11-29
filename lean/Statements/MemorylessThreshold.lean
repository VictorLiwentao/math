module

public import Mathlib.Computability.TuringDegree
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Set.Finite.Basic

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

end

section

namespace MemorylessOracle

open StrongSettling StrongSettling.Enumeration Set

abbrev stageWord (E : Enumeration) (s m : ℕ) := prefixCode (E.read s) m

theorem computableWord (E : Enumeration) : Computable₂ (stageWord E) := by
  let step (p : ℕ × ℕ) (t : ℕ × ℕ) := Nat.pair t.2 (E.read p.1 (t.1+1))
  have st : Computable₂ step := ((Primrec.to_comp Primrec₂.natPair).to₂.comp
    (Computable.snd.comp Computable.snd) (E.effective.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  have c := Computable.nat_rec (α := ℕ × ℕ) Computable.snd (E.effective.comp Computable.fst (Computable.const 0)) st
  apply c.of_eq
  rintro ⟨s,m⟩
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun p => Nat.pair p (E.read s (m+1))) ih

def markCode (m s : ℕ) := (Nat.pair m s)+1

def Candidate (E : Enumeration) (j x : ℕ) : Prop :=
  x = 0 ∨
    let m := (x-1).unpair.1
    let s := (x-1).unpair.2
    (s=0 ∨ stageWord E (s-1) m ≠ stageWord E s m) ∧ stageWord E s m = stageWord E (s+j) m

def hardFamily (E : Enumeration) (j : ℕ) := {x | Candidate E j x}

theorem mark_criterion (E : Enumeration) (s m j : ℕ) :
    markCode m s ∈ hardFamily E j ↔
      (s=0 ∨ stageWord E (s-1) m ≠ stageWord E s m) ∧ stageWord E s m = stageWord E (s+j) m := by
  simp [hardFamily,Candidate,markCode]

theorem final_word (E : Enumeration) {s m : ℕ} (h : E.modulus m ≤ s) :
    stageWord E s m = prefixCode E.answer m :=
  (prefix_eq _).mpr (E.final_at h)

theorem mark_final (E : Enumeration) (s m : ℕ) :
    (∀ j, markCode m s ∈ hardFamily E j) ↔ s = E.modulus m := by
  constructor
  · intro all
    have h := (mark_criterion E s m (E.modulus m)).mp (all _)
    have eq := h.2.trans (final_word E (by omega : E.modulus m ≤ s+E.modulus m))
    have low := (E.modulus_le_iff _ _).mpr ((prefix_eq _).mp eq)
    by_contra! ne
    have prev := final_word E (by omega : E.modulus m ≤ s-1)
    rcases h.1 with z|nz
    · omega
    · exact nz (prev.trans eq.symm)
  · rintro rfl j
    apply (mark_criterion ..).mpr
    have a := final_word E (le_refl (E.modulus m))
    refine ⟨?_,a.trans (final_word E (Nat.le_add_right ..)).symm⟩
    by_cases z : E.modulus m=0
    · exact Or.inl z
    · right
      intro eq
      have := (E.modulus_le_iff _ _).mpr ((prefix_eq _).mp (eq.trans a))
      omega

theorem hard_effective (E : Enumeration) : DecidablePresentation (hardFamily E) := by
  let p := (fun n : ℕ => Nat.unpair n)
  let x (q : ℕ) := (p q).2
  let u (q : ℕ) := p ((x q)-1)
  let j (q : ℕ) := (p q).1
  let m (q : ℕ) := (u q).1
  let s (q : ℕ) := (u q).2
  have xx : Computable x := Computable.snd.comp Computable.unpair
  have jj : Computable j := Computable.fst.comp Computable.unpair
  have sub := (Primrec.to_comp Primrec.nat_sub).to₂
  have uu : Computable u := Computable.unpair.comp (sub.comp xx (Computable.const 1))
  have mm : Computable m := Computable.fst.comp uu
  have ss : Computable s := Computable.snd.comp uu
  have ea := (Primrec.to_comp Primrec.eq.decide).to₂ (α := ℕ)
  let compare := fun a b : Bool => a || b
  let both := fun a b : Bool => a && b
  have orc := (Primrec.to_comp (Primrec.dom_bool₂ compare)).to₂
  have andc := (Primrec.to_comp (Primrec.dom_bool₂ both)).to₂
  have val := (computableWord E).comp ss mm
  have was := (computableWord E).comp (sub.comp ss (Computable.const 1)) mm
  have next := (computableWord E).comp ((Primrec.to_comp Primrec.nat_add).to₂.comp ss jj) mm
  have check := orc.comp (ea.comp xx (Computable.const 0))
    (andc.comp (orc.comp (ea.comp ss (Computable.const 0))
      ((Primrec.dom_bool (!·)).to_comp.comp (ea.comp was val))) (ea.comp val next))
  refine ⟨_,check,?_⟩
  intro i n
  simp [hardFamily,Candidate,compare,both,x,j,s,m,u,p]

theorem core_infinite (E : Enumeration) : (range (fun m => markCode m (E.modulus m))).Infinite := by
  apply Set.infinite_range_of_injective
  intro n m eq
  have h := Nat.succ.inj eq
  exact (Nat.pair_eq_pair.mp h).1

theorem hard_abstract (E : Enumeration) : ∀ j, (hardFamily E j).Infinite := by
  intro j
  apply (core_infinite E).mono
  rintro _ ⟨m,rfl⟩
  exact (mark_final E _ m).mpr rfl j

theorem hard_success (E : Enumeration) : ∃ G, Successful (hardFamily E) G := by
  let core := range (fun m => markCode m (E.modulus m))
  refine ⟨fun _ => core,(semantic (hardFamily E) (fun _ => core)).mpr ⟨fun _ => core_infinite E,?_⟩⟩
  rintro x _ ⟨m,rfl⟩ i _
  exact (mark_final E _ m).mpr rfl i

end MemorylessOracle

end

section

namespace MemorylessOracle

open Nat.Partrec.Code
open scoped Computability
open Set

/-- The first jump decides whether the computable stage test ever succeeds.
Inputs and indices of ordinary programs use Mathlib's actual interpreter. -/
theorem jump_exists (p : ℕ → ℕ → Bool) (hp : Computable₂ p) :
    ∃ h : ℕ → ℕ, Rel halts h ∧ ∀ n, (h n = 0 ↔ ¬∃ s, p n s = true) := by
  let search (n : ℕ) := Nat.rfind (fun s => Part.some (p n s))
  have pc : Partrec search := Partrec.rfind hp.partrec
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp pc)
  let query n := Nat.pair (Encodable.encode c) n
  have query_comp : Computable query :=
    (Primrec.to_comp Primrec₂.natPair).to₂.comp (Computable.const _) Computable.id
  have self : Rel halts halts := Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  refine ⟨fun n => halts (query n),rel_comp self (rel_of_comp query_comp),fun n => ?_⟩
  have dom : (search n).Dom ↔ ∃ s, p n s = true := by
    constructor
    · intro d
      obtain ⟨s,hs,_⟩ := Nat.rfind_dom.mp d
      exact ⟨s,(Part.mem_some_iff.mp hs).symm⟩
    · rintro ⟨s,hs⟩
      exact Nat.rfind_dom.mpr ⟨s,Part.mem_some_iff.mpr hs.symm,fun {_} _ => trivial⟩
  classical
  unfold halts query
  simp only [Nat.unpair_pair,Denumerable.ofNat_encode,hc]
  by_cases d : (search n).Dom <;> simp [d,← dom]

theorem decidable_upper : Universal halts := by
  classical
  rintro L ⟨m,hm,read⟩ _ ⟨G,good⟩
  let neg (q i : ℕ) := m (Nat.pair i q.unpair.1) && !(m (Nat.pair i q.unpair.2))
  let pair := (Primrec.to_comp Primrec₂.natPair).to₂
  have xy := Computable.unpair.comp (@Computable.fst ℕ ℕ _ _)
  have pred : Computable₂ neg :=
    ((Primrec.to_comp (Primrec.dom_bool₂ (fun a b => a && !b))).to₂.comp
      (hm.comp (pair.comp Computable.snd (Computable.fst.comp xy)))
      (hm.comp (pair.comp Computable.snd (Computable.snd.comp xy)))).to₂
  obtain ⟨h,hr,hp⟩ := jump_exists neg pred
  have test (x y : ℕ) : h (Nat.pair x y) = 0 ↔ y ∈ Intersection L x := by
    rw [hp]
    simp [neg,Intersection,read]
  let e (q : ℕ) := bif decide (h q = 0) then q.unpair.2 else q.unpair.1
  have out : Rel halts e := by
    let select (p : ℕ) := bif decide (p.unpair.1=0) then p.unpair.2.unpair.2 else p.unpair.2.unpair.1
    have s := Computable.snd.comp (@Computable.unpair)
    have y := Computable.unpair.comp s
    have ec : Computable select :=
      Computable.cond ((Primrec.to_comp Primrec.eq.decide).to₂.comp
        (Computable.fst.comp Computable.unpair) (Computable.const 0))
        (Computable.snd.comp y) (Computable.fst.comp y)
    have main := rel_comp (rel_of_comp (O := (halts : ℕ →. ℕ)) ec)
      (rel_pair hr (rel_of_comp Computable.id))
    simpa only [select,e,Nat.unpair_pair,id_eq] using main
  refine ⟨e,(rel_iff _ _).mp out,(semantic _ _).mpr ?_⟩
  have image (x : ℕ) : range (fun n => e (Nat.pair x n)) = Intersection L x := by
    ext y
    constructor
    · rintro ⟨n,rfl⟩
      by_cases hit : h (Nat.pair x n) = 0
      · simpa [e,hit] using (test x n).mp hit
      · simp [e,hit,Intersection]
    · intro mem
      exact ⟨y,by simp [e,(test x y).mpr mem]⟩
  exact ⟨fun x => (image x).symm ▸ (((semantic L G).mp good).1 x).mono (((semantic L G).mp good).2 x),
    fun x => (image x).subset⟩

end MemorylessOracle

end

section

namespace MemorylessOracle

open Set StrongSettling
open scoped Computability

set_option maxHeartbeats 3000000 in
theorem recover_core (E : Enumeration) (O : ℕ →. ℕ) (imp : Implements O (hardFamily E)) :
    (E.answer : ℕ →. ℕ) ≤ᵀ O := by
  classical
  obtain ⟨e,re,good⟩ := imp
  let out t := e (Nat.pair 0 t)
  let index (x : ℕ) := (x-1).unpair.1
  let stage (x : ℕ) := (x-1).unpair.2
  have code (x : ℕ) (pos : x ≠ 0) : x = markCode (index x) (stage x) := by
    simp [index,stage,markCode,Nat.pair_unpair]; omega
  have sound (t : ℕ) (pos : out t ≠ 0) : stage (out t) = E.modulus (index (out t)) := by
    apply (mark_final ..).mp
    intro j
    rw [← code _ pos]
    exact ((semantic ..).mp good).2 0 (mem_range_self t) j (Or.inl rfl)
  have huge (n : ℕ) : ∃ t, out t ≠ 0 ∧ n ≤ index (out t) := by
    by_contra! h
    have bound : (range out).Finite := by
      apply (((Finset.range n).finite_toSet).image fun i => markCode i (E.modulus i)).insert 0 |>.subset
      rintro _ ⟨t,rfl⟩
      by_cases pos : out t = 0
      · exact Or.inl pos
      · exact Or.inr ⟨_,Finset.mem_range.mpr (h t pos),by change markCode _ (E.modulus _) = _; rw [← sound t pos,← code _ pos]⟩
    exact (good.1 0) bound
  let test (q : ℕ) := if out q.unpair.2 ≠ 0 ∧ q.unpair.1 ≤ index (out q.unpair.2) then 0 else 1
  have test_rule (n t : ℕ) : test (Nat.pair n t) = 0 ↔ out t ≠ 0 ∧ n ≤ index (out t) := by
    simp [test]
  have searches n : ∃ t, test (Nat.pair n t) = 0 := by obtain ⟨t,h⟩ := huge n; exact ⟨t,(test_rule ..).mpr h⟩
  have pair := (Primrec.to_comp Primrec₂.natPair).to₂
  have ro : Rel O out := rel_comp ((rel_iff ..).mpr re) (rel_of_comp (pair.comp (Computable.const 0) Computable.id))
  have first : Computable (fun q : ℕ => q.unpair.1) := Computable.fst.comp Computable.unpair
  have second : Computable (fun q : ℕ => q.unpair.2) := Computable.snd.comp Computable.unpair
  have sub := ((Primrec.to_comp Primrec.nat_sub).to₂.comp Computable.id (Computable.const 1))
  have ic : Computable index := first.comp sub
  have sc : Computable stage := second.comp sub
  let cond (q : ℕ) := (!decide (q.unpair.2=0)) && decide (q.unpair.1 ≤ index q.unpair.2)
  let check (q : ℕ) := bif cond q then 0 else 1
  have ce : Computable (fun q : ℕ => decide (q.unpair.2=0)) :=
    (Primrec.to_comp Primrec.eq.decide).to₂.comp second (Computable.const 0)
  have cl : Computable (fun q : ℕ => decide (q.unpair.1 ≤ index q.unpair.2)) :=
    (Primrec.to_comp Primrec.nat_le.decide).to₂.comp first (ic.comp second)
  have cc : Computable cond := (Primrec.dom_bool₂ (· && ·)).to_comp.to₂.comp
    ((Primrec.dom_bool (!·)).to_comp.comp ce) cl
  have pred : Computable check := Computable.cond cc (Computable.const 0) (Computable.const 1)
  have rt : Rel O test := by
    have r := rel_comp (rel_of_comp (O := O) pred) (rel_pair (rel_of_comp first) (rel_comp ro (rel_of_comp second)))
    apply r.of_eq
    intro q
    change Part.some (check _) = Part.some (test q)
    simp only [test,check,cond,Nat.unpair_pair]
    by_cases z : out q.unpair.2 = 0 <;> by_cases le : q.unpair.1 ≤ index (out q.unpair.2) <;> simp [z,le]
  let t n := Nat.find (searches n)
  have atT n := (test_rule n (t n)).mp (Nat.find_spec (searches n))
  have rv := rel_comp (rel_of_comp sc) (rel_comp ro (rel_search rt searches))
  have main := rel_comp (rel_of_comp (O := O) (E.effective.comp first second))
    (rel_pair rv (rel_of_comp Computable.id))
  apply (rel_iff ..).mp
  apply main.of_eq
  intro n
  change Part.some (E.read (Nat.pair (stage (out (t n))) n).unpair.1
    (Nat.pair (stage (out (t n))) n).unpair.2) = _
  rw [Nat.unpair_pair,sound _ (atT n).1]
  exact congrArg Part.some (E.final_at le_rfl _ (atT n).2)

end MemorylessOracle

end

section

namespace MemorylessOracle

open Nat.Partrec.Code StrongSettling

open scoped Computability

def approx (s q : ℕ) :=
  (evaln s (Denumerable.ofNat Nat.Partrec.Code q.unpair.1) q.unpair.2).isSome

def haltingStages : Enumeration where
  read s n := (approx s n).toNat
  effective := by
    let pair := Computable.unpair.comp (@Computable.snd ℕ ℕ _ _)
    have code := (Primrec.ofNat Nat.Partrec.Code).to_comp.comp (Computable.fst.comp pair)
    have v := primrec_evaln.to_comp.comp ((Computable.fst.pair code).pair (Computable.snd.comp pair))
    exact ((Primrec.dom_bool Bool.toNat).to_comp.comp (Primrec.option_isSome.to_comp.comp v)).to₂
  bit s i := by cases h : approx s i <;> decide
  increases := by
    intro s t st i
    cases h : approx s i
    · exact Nat.zero_le _
    · have e : approx t i = true := by
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
        exact Option.isSome_iff_exists.mpr ⟨v,evaln_mono st hv⟩
      rw [e]

theorem halting_answer : haltingStages.answer = halts := by
  funext q
  classical
  have equiv : (∃ s, haltingStages.read s q = 1) ↔ (eval (Denumerable.ofNat Nat.Partrec.Code q.unpair.1) q.unpair.2).Dom := by
    constructor
    · rintro ⟨s,hs⟩
      have ok : approx s q = true := by cases h : approx s q <;> simp [haltingStages,h] at *
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
      exact Part.dom_iff_mem.mpr ⟨v,evaln_sound hv⟩
    · intro dom
      obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp dom
      obtain ⟨s,hs⟩ := evaln_complete.mp hv
      have ok : approx s q = true := Option.isSome_iff_exists.mpr ⟨v,hs⟩
      exact ⟨s,by simp [haltingStages,ok]⟩
  unfold Enumeration.answer halts
  rw [equiv]

/-- The least universal oracle for arbitrary-repeat texts of uniformly
decidable infinite languages is the degree of the ordinary halting problem.
One fixed presentation with an infinite common core forces the lower bound. -/
theorem decidable_threshold : Universal halts ∧
    (∀ O, Universal O → (halts : ℕ →. ℕ) ≤ᵀ O) ∧
    ∃ L, DecidablePresentation L ∧ (∀ i, (L i).Infinite) ∧ (∃ G, Successful L G) ∧
      (∃ A : Set ℕ, A.Infinite ∧ ∀ i, A ⊆ L i) ∧
      ∀ O, Implements O L → (halts : ℕ →. ℕ) ≤ᵀ O := by
  let E := haltingStages
  have bound (O : ℕ →. ℕ) (h : Implements O (hardFamily E)) : (halts : ℕ →. ℕ) ≤ᵀ O := by
    rw [← halting_answer]
    exact recover_core E O h
  refine ⟨decidable_upper,fun O h => bound O (h _ (hard_effective E) (hard_abstract E) (hard_success E)),
    hardFamily E,hard_effective E,hard_abstract E,hard_success E,?_,bound⟩
  refine ⟨_,core_infinite E,fun i => ?_⟩
  rintro _ ⟨m,rfl⟩
  exact (mark_final E _ m).mpr rfl i

/-- Exact degree-theoretic characterization of the universal oracles. -/
theorem universal_iff (O : ℕ →. ℕ) : Universal O ↔ (halts : ℕ →. ℕ) ≤ᵀ O := by
  refine ⟨decidable_threshold.2.1 O,fun h L pres infinite good => ?_⟩
  obtain ⟨e,he,ok⟩ := decidable_upper L pres infinite good
  exact ⟨e,he.trans h,ok⟩

end MemorylessOracle

end
