module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.TuringDegree
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Computability.Primrec.List

@[expose] public section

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

namespace RobustTelltales
set_option maxHeartbeats 2000000
open Finset Classical MemorylessOracle

def Covering (L : ℕ → Set ℕ) := ∀ i j,
  L i ⊆ L j ∨ L j ⊆ L i ∨ L i ∪ L j = Set.univ

def core (L : ℕ → Set ℕ) (i : ℕ) := {x | x ∈ L i ∧ ∀ j, L j ⊂ L i → x ∉ L j}

noncomputable def missed (T : Finset ℕ) (A : Set ℕ) := T.filter (fun x => x ∉ A)

def Tell (q : ℕ) (L : ℕ → Set ℕ) (i : ℕ) (T : Finset ℕ) :=
  (↑T : Set ℕ) ⊆ L i ∧ ∀ j, L j ⊂ L i → q ≤ (missed T (L j)).card

theorem tell_mono {q L i S T} (h : Tell q L i S) (inc : S ⊆ T) (sub : (↑T : Set ℕ) ⊆ L i) :
    Tell q L i T :=
  ⟨sub,fun j sm => (h.2 j sm).trans (card_le_card (Finset.filter_subset_filter _ inc))⟩

theorem strict_test {L : ℕ → Set ℕ} (cover : Covering L) (proper : ∀ i,L i ≠ Set.univ) (i j : ℕ) :
    L j ⊂ L i ↔ (∃ x, x ∈ L i ∧ x ∉ L j) ∧ (∃ y, y ∉ L i ∧ y ∉ L j) := by
  classical
  constructor
  · intro less
    obtain ⟨x,xi,xj⟩ := Set.not_subset.mp less.2
    obtain ⟨y,_,yi⟩ := Set.not_subset.mp (show ¬ Set.univ ⊆ L i from fun h => proper i (Set.eq_univ_of_univ_subset h))
    exact ⟨⟨x,xi,xj⟩,⟨y,yi,fun yj => yi (less.1 yj)⟩⟩
  · rintro ⟨⟨x,xi,xj⟩,⟨y,yi,yj⟩⟩
    rcases cover i j with a | a | eq
    · exact False.elim (xj (a xi))
    · exact ⟨a,fun h => xj (h xi)⟩
    · have u : y ∈ L i ∪ L j := eq.symm ▸ Set.mem_univ y
      exact False.elim (u.elim yi yj)

theorem chain_below {L : ℕ → Set ℕ} {i j k} (proper : L i ≠ Set.univ) (cover : Covering L)
    (a : L j ⊂ L i) (b : L k ⊂ L i) : L j ⊆ L k ∨ L k ⊆ L j := by
  rcases cover j k with h | h | eq
  · exact .inl h
  · exact .inr h
  · exact False.elim (proper (Set.eq_univ_of_univ_subset (eq ▸ Set.union_subset a.1 b.1)))

theorem cover_finite {L : ℕ → Set ℕ} {i} (proper : L i ≠ Set.univ) (cover : Covering L)
    (nonempty : ∃ j,L j ⊂ L i) (s : Finset ℕ) (inc : ∀ x ∈ s, ∃ j,L j ⊂ L i ∧ x ∈ L j) :
    ∃ j,L j ⊂ L i ∧ (↑s : Set ℕ) ⊆ L j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨j,h⟩ := nonempty
    exact ⟨j,h,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨j,hj,sj⟩ := ih (fun x hx => inc x (Finset.mem_insert_of_mem hx))
    obtain ⟨k,hk,ak⟩ := inc a (mem_insert_self ..)
    rcases chain_below proper cover hj hk with sub|sub
    · exact ⟨k,hk,fun x hx => (mem_insert.mp hx).elim (fun e => e ▸ ak) (fun m => sub (sj m))⟩
    · exact ⟨j,hj,fun x hx => (mem_insert.mp hx).elim (fun e => e ▸ sub ak) (fun h => sj h)⟩

theorem core_criterion {L : ℕ → Set ℕ} {i q : ℕ} (proper : L i ≠ Set.univ) (cover : Covering L)
    (nonempty : ∃ j,L j ⊂ L i) (T : Finset ℕ) (sub : (↑T : Set ℕ) ⊆ L i) :
    Tell q L i T ↔ q ≤ (T.filter (fun x => x ∈ core L i)).card := by
  classical
  constructor
  · intro tell
    let outside := T.filter (fun x => x ∉ core L i)
    have ex (x) (hx : x∈outside) : ∃ j,L j ⊂ L i ∧ x ∈ L j := by
      obtain ⟨mem,non⟩ := mem_filter.mp hx
      by_contra! no
      exact non ⟨sub mem,no⟩
    obtain ⟨j,hj,covered⟩ := cover_finite proper cover nonempty outside ex
    apply (tell.2 j hj).trans (card_le_card ?_)
    intro x hx
    obtain ⟨xt,miss⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨xt,?_⟩
    by_contra bad
    exact miss (covered (mem_filter.mpr ⟨xt,bad⟩))
  · intro count
    refine ⟨sub,fun j hj => count.trans (card_le_card ?_)⟩
    intro x hx
    obtain ⟨xt,xc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xt,xc.2 j hj⟩

def initial (m : ℕ → Bool) (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => bif m (Nat.pair i n) then n :: initial m i n else initial m i n

theorem mem_initial (m i n x) : x ∈ initial m i n ↔ x < n ∧ m (Nat.pair i x) = true := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    cases h : m (Nat.pair i n) <;> simp [initial,h,ih] <;> grind

def top (s : List ℕ) := s.foldr max 0

theorem le_top {x : ℕ} {s : List ℕ} (h : x ∈ s) : x ≤ top s := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    rcases List.mem_cons.mp h with e | e
    · exact e ▸ le_max_left .. 
    · exact (ih e).trans (le_max_right ..)

theorem comp_top : Computable (fun w => top (Denumerable.ofNat (List ℕ) w)) :=
  (Primrec.list_foldr (Primrec.ofNat (List ℕ)) (Primrec.const 0)
    (Primrec.to₂ (Primrec.comp Primrec.nat_max (Primrec.snd : Primrec (fun a : ℕ × (ℕ × ℕ) => a.2))))).to_comp

theorem computable_initial (m : ℕ → Bool) (hm : Computable m) : Computable₂ (initial m) := by
  let step (z : (ℕ × ℕ) × (ℕ × List ℕ)) :=
    bif m (Nat.pair z.1.1 z.2.1) then z.2.1 :: z.2.2 else z.2.2
  let pair := (Primrec.to_comp Primrec₂.natPair).to₂
  let left := @Computable.fst (ℕ × ℕ) (ℕ × List ℕ) _ _
  let right := @Computable.snd (ℕ × ℕ) (ℕ × List ℕ) _ _
  have cond := hm.comp (pair.comp (Computable.fst.comp left) (Computable.fst.comp right))
  have add := (Primrec.to_comp (Primrec.list_cons (α := ℕ))).to₂.comp
    (Computable.fst.comp right) (Computable.snd.comp right)
  have hc : Computable step := Computable.cond cond add (Computable.snd.comp right)
  have aux := Computable.nat_rec (α := ℕ × ℕ) Computable.snd (Computable.const ([] : List ℕ)) hc.to₂
  apply aux.of_eq
  rintro ⟨i,n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change (bif m (Nat.pair i n) then n :: _ else _) = _
    unfold initial
    cases m (Nat.pair i n) <;> simp_all [step]

theorem comp_initial (m : ℕ → Bool) (hm : Computable m) :
    Computable (fun z : ℕ => Encodable.encode (initial m z.unpair.1 (z.unpair.2+1))) :=
  Primrec.encode.to_comp.comp ((computable_initial m hm).comp
    (Computable.fst.comp Computable.unpair) (Computable.succ.comp (Computable.snd.comp Computable.unpair)))

/-- Selectors return an ordinary natural-number encoding of a completed list. -/
def Selects (O : ℕ →. ℕ) (q : ℕ) (L : ℕ → Set ℕ) :=
  ∃ e : ℕ → ℕ, Rel O e ∧ ∀ i, Tell q L i (Denumerable.ofNat (List ℕ) (e i)).toFinset

def Bounds (O : ℕ →. ℕ) (q : ℕ) (L : ℕ → Set ℕ) :=
  ∃ b : ℕ → ℕ, Rel O b ∧ ∀ i, ∃ T : Finset ℕ, Tell q L i T ∧ ∀ x ∈ T, x ≤ b i

theorem selector_iff {L : ℕ → Set ℕ} (pres : DecidablePresentation L) (O : ℕ →. ℕ) (q : ℕ) :
    Selects O q L ↔ Bounds O q L := by
  obtain ⟨m,hm,read⟩ := pres
  constructor
  · rintro ⟨e,he,cert⟩
    exact ⟨fun i => top (Denumerable.ofNat (List ℕ) (e i)),rel_comp (rel_of_comp comp_top) he,
      fun i => ⟨_,cert i,fun x hx => le_top (List.mem_toFinset.mp hx)⟩⟩
  · rintro ⟨b,hb,cert⟩
    let e i := Encodable.encode (initial m i (b i + 1))
    have rel : Rel O e := by
      apply (rel_comp (rel_of_comp (comp_initial m hm)) (rel_pair (rel_of_comp Computable.id) hb)).of_eq
      intro i
      simp [e]
    refine ⟨e,rel,fun i => ?_⟩
    obtain ⟨T,ht,bd⟩ := cert i
    simp only [e,Denumerable.ofNat_encode]
    apply tell_mono ht
    · intro x hx
      exact List.mem_toFinset.mpr ((mem_initial ..).2 ⟨Nat.lt_succ_of_le (bd _ hx),(read _ _).mp (ht.1 hx)⟩)
    · intro x hx
      exact (read _ _).mpr ((mem_initial ..).1 (List.mem_toFinset.mp hx)).2

end RobustTelltales

end

section

namespace RobustTelltales
set_option maxHeartbeats 300000
open MemorylessOracle Finset Classical

theorem initial_nodup (m i n) : (initial m i n).Nodup := by
  induction n with
  | zero => simp [initial]
  | succ n ih => cases h : m (Nat.pair i n) <;> simp [initial,h,ih,mem_initial]

def diffRead (m : ℕ → Bool) (z : ℕ) :=
  m (Nat.pair z.unpair.1.unpair.1 z.unpair.2) && !m (Nat.pair z.unpair.1.unpair.2 z.unpair.2)

section
variable {X : Type} [Primcodable X]
theorem effectiveFst {f : X → ℕ} (h : Computable f) :
    Computable (fun x => (f x).unpair.1) :=
  Computable.fst.comp (Computable.unpair.comp h)

theorem effectiveSnd {f : X → ℕ} (h : Computable f) :
    Computable (fun x => (f x).unpair.2) :=
  Computable.snd.comp (Computable.unpair.comp h)

theorem effectivePair {f g : X → ℕ} (a : Computable f) (b : Computable g) :
    Computable (fun x => Nat.pair (f x) (g x)) :=
  (Primrec.to_comp Primrec₂.natPair).to₂.comp a b

theorem effectiveNeg {f : X → Bool} (a : Computable f) : Computable (fun x => !f x) :=
  (Primrec.dom_bool (!·)).to_comp.comp a

theorem effectiveAnd {f g : X → Bool} (a : Computable f) (b : Computable g) :
    Computable (fun x => f x && g x) :=
  (Primrec.to_comp (Primrec.dom_bool₂ (· && ·))).to₂.comp a b

theorem effectiveRead {m : ℕ → Bool} {f g : X → ℕ} (hm : Computable m)
    (a : Computable f) (b : Computable g) : Computable (fun x => m (Nat.pair (f x) (g x))) :=
  hm.comp (effectivePair a b)

end

theorem computableDiff {m : ℕ → Bool} (hm : Computable m) : Computable (diffRead m) := by
  unfold diffRead
  exact effectiveAnd (effectiveRead hm (effectiveFst (effectiveFst Computable.id)) (effectiveSnd Computable.id))
    (effectiveNeg (effectiveRead hm (effectiveSnd (effectiveFst Computable.id)) (effectiveSnd Computable.id)))

theorem missed_count {m : ℕ → Bool} {L : ℕ → Set ℕ} (read : ∀ i x, x ∈ L i ↔ m (Nat.pair i x)=true) (i j n) :
    (initial (diffRead m) (Nat.pair i j) n).length =
      (missed (initial m i n).toFinset (L j)).card := by
  classical
  rw [← List.toFinset_card_of_nodup (initial_nodup ..)]
  apply congrArg Finset.card
  ext x
  simp [missed,mem_initial,diffRead,read,and_assoc,and_left_comm]

/-- The argument z encodes the proposed prefix, while w encodes a smaller target and
the two points witnessing proper inclusion. All searches within the prefix are bounded. -/
def rejected (q : ℕ) (m : ℕ → Bool) (z w : ℕ) : Bool :=
  let i := z.unpair.1
  let n := z.unpair.2+1
  let j := w.unpair.1
  let x := w.unpair.2.unpair.1
  let y := w.unpair.2.unpair.2
  m (Nat.pair i x) && !m (Nat.pair j x) && !m (Nat.pair i y) && !m (Nat.pair j y) &&
    decide ((initial (diffRead m) (Nat.pair i j) n).length < q)

theorem computableRejected (q : ℕ) {m : ℕ → Bool} (hm : Computable m) :
    Computable₂ (rejected q m) := by
  let ci := effectiveFst (@Computable.fst ℕ ℕ _ _)
  let cn := Computable.succ.comp (effectiveSnd (@Computable.fst ℕ ℕ _ _))
  let cj := effectiveFst (@Computable.snd ℕ ℕ _ _)
  let cx := effectiveFst (effectiveSnd (@Computable.snd ℕ ℕ _ _))
  let cy := effectiveSnd (effectiveSnd (@Computable.snd ℕ ℕ _ _))
  have count : Computable (fun p : ℕ × ℕ => (initial (diffRead m)
      (Nat.pair p.1.unpair.1 p.2.unpair.1) (p.1.unpair.2+1)).length) :=
    (Primrec.list_length (α := ℕ)).to_comp.comp ((computable_initial _ (computableDiff hm)).comp
      (effectivePair ci cj) cn)
  have small := (Primrec.to_comp Primrec.nat_lt.decide).to₂.comp count (Computable.const q)
  have all := effectiveAnd (effectiveAnd (effectiveAnd (effectiveAnd (effectiveRead hm ci cx)
    (effectiveNeg (effectiveRead hm cj cx))) (effectiveNeg (effectiveRead hm ci cy)))
    (effectiveNeg (effectiveRead hm cj cy))) small
  exact all.to₂

theorem rejected_iff {L : ℕ → Set ℕ} {m : ℕ → Bool} (read : ∀ i x,x∈L i ↔ m (Nat.pair i x)=true)
    (proper : ∀ i,L i ≠ Set.univ) (cover : Covering L) (q i n : ℕ) :
    (¬ ∃ w,rejected q m (Nat.pair i n) w=true) ↔ Tell q L i (initial m i (n+1)).toFinset := by
  classical
  have prop (j x y : ℕ) : rejected q m (Nat.pair i n) (Nat.pair j (Nat.pair x y)) = true ↔
      x∈L i ∧ x∉L j ∧ y∉L i ∧ y∉L j ∧ (missed (initial m i (n+1)).toFinset (L j)).card < q := by
    simp [rejected,read,missed_count read,and_assoc]
  constructor
  · intro good
    refine ⟨fun x hx => (read i x).mpr ((mem_initial ..).mp (List.mem_toFinset.mp hx)).2,?_⟩
    intro j smaller
    obtain ⟨⟨x,xi,xj⟩,⟨y,yi,yj⟩⟩ := (strict_test cover proper i j).mp smaller
    by_contra! low
    exact good ⟨_,(prop j x y).2 ⟨xi,xj,yi,yj,low⟩⟩
  · rintro tell ⟨w,hw⟩
    let j := w.unpair.1
    let x := w.unpair.2.unpair.1
    let y := w.unpair.2.unpair.2
    have rep : Nat.pair j (Nat.pair x y) = w := by simp [j,x,y]
    obtain ⟨xi,xj,yi,yj,low⟩ := (prop j x y).1 (rep.symm ▸ hw)
    exact (not_lt_of_ge (tell.2 j ((strict_test cover proper i j).2 ⟨⟨_,xi,xj⟩,⟨_,yi,yj⟩⟩))) low

theorem jump_selector {L : ℕ → Set ℕ} (pres : DecidablePresentation L) (proper : ∀ i,L i ≠ Set.univ)
    (cover : Covering L) (q : ℕ) (promised : ∀ i,∃ T,Tell q L i T) :
    Selects halts q L := by
  classical
  apply (selector_iff pres ..).2
  obtain ⟨m,hm,read⟩ := pres
  obtain ⟨h,hr,decision⟩ := jump_exists _ (computableRejected q hm)
  have test i n : h (Nat.pair i n)=0 ↔ Tell q L i (initial m i (n+1)).toFinset :=
    (decision _).trans (rejected_iff read proper cover q i n)
  have found (i) : ∃ t, h (Nat.pair i t)=0 := by
    obtain ⟨T,ht⟩ := promised i
    refine ⟨top T.toList,(test ..).2 (tell_mono ht ?_ ?_)⟩
    · intro x hx
      exact List.mem_toFinset.mpr ((mem_initial ..).2
        ⟨Nat.lt_succ_of_le (le_top (Finset.mem_toList.mpr hx)),(read i x).mp (ht.1 hx)⟩)
    · intro x hx
      exact (read i x).mpr ((mem_initial ..).1 (List.mem_toFinset.mp hx)).2
  refine ⟨_,rel_search hr found,fun i => ⟨_,(test ..).1 (Nat.find_spec (found i)),?_⟩⟩
  exact fun x hx => Nat.le_of_lt_succ ((mem_initial ..).mp (List.mem_toFinset.mp hx)).1

end RobustTelltales

end

section

namespace RobustTelltales.Columns
open Finset MemorylessOracle

/-- Even indices are base supports, odd ones represent a candidate first
halting stage. Inactive candidates omit a fresh private marker. -/
def base (e : ℕ) := 2*e
def trial (e t : ℕ) := 2*(Nat.pair e t)+1
def source (i : ℕ) := (i/2).unpair.1
def stage (i : ℕ) := (i/2).unpair.2
def active (hit : ℕ → ℕ → Bool) (i : ℕ) : Bool := decide (i%2=1) && hit (source i) (stage i)
def owner (hit : ℕ → ℕ → Bool) (i : ℕ) := bif active hit i then base (source i) else i
def marker (c : ℕ) := Nat.pair c 0
def entry (c t a : ℕ) := Nat.pair c (Nat.pair t a + 1)
def block (q c t : ℕ) := (range q).image (entry c t)

def extra (hit : ℕ → ℕ → Bool) (q i : ℕ) :=
  if active hit i then block q (owner hit i) (stage i) else ∅

def language (hit : ℕ → ℕ → Bool) (q i : ℕ) :=
  {x : ℕ | x ≠ marker (owner hit i) ∧ x ∉ extra hit q i}

theorem entry_inj (c t : ℕ) : Function.Injective (entry c t) := by
  intro a b eq
  have e := congrArg (fun n : ℕ => (n.unpair.2-1).unpair.2) eq
  simpa [entry] using e

theorem block_card (q c t) : (block q c t).card = q := by
  rw [block,Finset.card_image_of_injective _ (entry_inj c t),Finset.card_range]

theorem same_column {hit q i x} (hx : x ∉ language hit q i) : x.unpair.1 = owner hit i := by
  by_contra ne
  apply hx
  refine ⟨fun eq => ne (by simp [eq,marker]),?_⟩
  intro he
  unfold extra at he
  split at he
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    simp [entry] at ne
  · simp at he

theorem base_eq (hit : ℕ → ℕ → Bool) (q e) :
    language hit q (base e) = {x | x ≠ marker (base e)} := by
  ext x
  simp [language,extra,owner,active,base]

theorem trial_parts (hit : ℕ → ℕ → Bool) (e t) :
    source (trial e t) = e ∧ stage (trial e t) = t ∧ active hit (trial e t) = hit e t := by
  have h : (2 * Nat.pair e t+1)/2 = Nat.pair e t := by omega
  simp [source,stage,active,trial,h]

theorem active_id {hit i} (h : active hit i = true) : i = trial (source i) (stage i) := by
  have odd : i%2=1 := (show i%2=1 ∧ hit (source i) (stage i) = true by simpa [active] using h).1
  simp [trial,source,stage]
  omega

theorem unicity {hit : ℕ → ℕ → Bool}
    (unique : ∀ e t s, hit e t = true → hit e s = true → t=s)
    {i j} (hi : active hit i = true) (hj : active hit j = true)
    (co : owner hit i = owner hit j) : i = j := by
  have so : source i = source j := by simpa [owner,hi,hj,base] using co
  have ti := (show i%2=1 ∧ hit (source i) (stage i) = true by simpa [active] using hi).2
  have tj := (show j%2=1 ∧ hit (source j) (stage j) = true by simpa [active] using hj).2
  have same := unique _ _ _ ti (so ▸ tj)
  exact (active_id hi).trans ((congrArg₂ trial so same).trans (active_id hj).symm)

theorem covering {hit : ℕ → ℕ → Bool} (q)
    (unique : ∀ e t s, hit e t = true → hit e s = true → t=s) : Covering (language hit q) := by
  intro i j
  by_cases eq : owner hit i = owner hit j
  · cases hi : active hit i <;> cases hj : active hit j
    · exact Or.inl (fun x hx => ⟨eq ▸ hx.1,by simp [extra,hj]⟩)
    · exact Or.inr (Or.inl (fun x hx => ⟨eq.symm ▸ hx.1,by simp [extra,hi]⟩))
    · exact Or.inl (fun x hx => ⟨eq ▸ hx.1,by simp [extra,hj]⟩)
    · exact Or.inl ((unicity unique hi hj eq) ▸ Set.Subset.rfl)
  · right; right
    apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ language hit q i
    · exact Or.inl h
    · exact Or.inr (by by_contra b; exact eq ((same_column h).symm.trans (same_column b)))

theorem smaller {hit : ℕ → ℕ → Bool} (q : ℕ) {i j} (sub : language hit q j ⊂ language hit q i) :
    owner hit i = owner hit j ∧ active hit j = true := by
  have marker_no : marker (owner hit i) ∉ language hit q i := fun h => h.1 rfl
  have co : owner hit i = owner hit j := by
    simpa [marker] using same_column (fun h => marker_no (sub.1 h))
  refine ⟨co,?_⟩
  cases h : active hit j with
  | true => rfl
  | false => exact False.elim (sub.2 (fun x hx => ⟨co ▸ hx.1,by simp [extra,h]⟩))

theorem promised {hit : ℕ → ℕ → Bool} (q)
    (unique : ∀ e t s, hit e t = true → hit e s = true → t=s) :
    ∀ i, ∃ T, Tell q (language hit q) i T := by
  classical
  intro i
  by_cases sub : ∃ j,language hit q j ⊂ language hit q i
  · obtain ⟨j,hj⟩ := sub
    obtain ⟨eq,aj⟩ := smaller q hj
    have ai : active hit i = false := Bool.eq_false_iff.mpr (fun a =>
      hj.2 ((unicity unique a aj eq) ▸ Set.Subset.rfl))
    let T := block q (owner hit j) (stage j)
    refine ⟨T,fun x hx => ⟨?_,by simp [extra,ai]⟩,?_⟩
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      intro he
      have z := congrArg (fun n : ℕ => n.unpair.2) he
      simp [entry,marker] at z
    · intro k hk
      obtain ⟨eq',ak⟩ := smaller q hk
      have ke : k=j := unicity unique ak aj (eq'.symm.trans eq)
      subst k
      have all : missed T (language hit q j)=T := by
        apply Finset.filter_true_of_mem
        exact fun x hx h => h.2 (by simpa [extra,aj,T] using hx)
      rw [all,block_card]
  · exact ⟨∅,by simp,fun j h => False.elim (sub ⟨j,h⟩)⟩

end RobustTelltales.Columns

end

section

namespace RobustTelltales.Columns
open Finset MemorylessOracle

def fits (L : ℕ → Set ℕ) (p n : List ℕ) (i : ℕ) :=
  (∀ x ∈ p, x ∈ L i) ∧ (∀ x ∈ n, x ∉ L i)

def sampleBound (p n : List ℕ) :=
  let m := max (top p) (top n)
  2 * Nat.pair (m+1) (m+1) + 2*(m+1)+2

theorem strict_trial {hit : ℕ → ℕ → Bool} {e t : ℕ} (ok : hit e t = true) {q : ℕ} (pos : 0 < q) :
    language hit q (trial e t) ⊂ language hit q (base e) := by
  obtain ⟨es,et,on⟩ := trial_parts hit e t
  rw [base_eq]
  have co : owner hit (trial e t) = base e := by simp [owner,on,ok,es]
  refine ⟨fun x hx => co ▸ hx.1,?_⟩
  intro sub
  have baseMem : entry (base e) t 0 ≠ marker (base e) := by
    intro eq
    have z := congrArg (fun n : ℕ => n.unpair.2) eq
    simp [entry,marker] at z
  have mem := sub (a:=entry (base e) t 0) baseMem
  apply mem.2
  simp only [extra,on,ok,ite_true,co,et]
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr pos,rfl⟩

theorem bound_stage {hit : ℕ → ℕ → Bool} {e t : ℕ} (ok : hit e t = true) {q : ℕ} (pos : 0 < q)
    {T : Finset ℕ} (tell : Tell q (language hit q) (base e) T) {b : ℕ} (bd : ∀ x ∈ T,x ≤ b) : t ≤ b := by
  classical
  obtain ⟨es,et,on⟩ := trial_parts hit e t
  have co : owner hit (trial e t) = base e := by simp [owner,on,ok,es]
  have many := tell.2 _ (strict_trial ok pos)
  obtain ⟨x,xt⟩ := Finset.card_pos.mp (pos.trans_le many)
  obtain ⟨xt,hm⟩ := Finset.mem_filter.mp xt
  have bn := tell.1 xt
  rw [base_eq] at bn
  have inBlock : x ∈ extra hit q (trial e t) := by
    by_contra bad
    exact hm ⟨co.symm ▸ bn,bad⟩
  simp only [extra,on,ok,ite_true,co,et] at inBlock
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp inBlock
  exact (Nat.left_le_pair t a).trans ((Nat.le_succ _).trans ((Nat.right_le_pair _ _).trans (bd _ xt)))

/-- If a sample uses the exceptional block, a negative example reveals its
machine and stage. Otherwise the base support has the same trace. -/
theorem finite_search {hit : ℕ → ℕ → Bool} (q : ℕ) (p n : List ℕ) :
    (∃ i, fits (language hit q) p n i) ↔ ∃ i < sampleBound p n, fits (language hit q) p n i := by
  classical
  refine ⟨?_,fun ⟨i,_,h⟩ => ⟨i,h⟩⟩
  rintro ⟨i,keep,drop⟩
  let M := max (top p) (top n)
  have pn {x} (h : x ∈ p) : x ≤ M := (le_top h).trans (le_max_left ..)
  have nn {x} (h : x ∈ n) : x ≤ M := (le_top h).trans (le_max_right ..)
  have small {x} (h : x ≤ 2*(M+1)) : x < sampleBound p n := by
    change x < 2*Nat.pair (M+1) (M+1)+2*(M+1)+2
    omega
  by_cases empty : n = []
  · refine ⟨base (M+1),small le_rfl,fun x hx => ?_,by simp [empty]⟩
    rw [base_eq]
    intro e
    have big := Nat.left_le_pair (base (M+1)) 0
    have le := pn hx
    change x = marker (base (M+1)) at e
    dsimp [base,marker] at e big
    omega
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ empty
  cases aa : active hit i with
  | false =>
    have eq : y = marker i := by
      by_contra ne
      exact drop y hy ⟨by simpa [owner,aa] using ne,by simp [extra,aa]⟩
    have bound := Nat.left_le_pair i 0
    change i ≤ marker i at bound
    refine ⟨i,small ?_,keep,drop⟩
    have le := nn hy
    omega
  | true =>
    have co : owner hit i = base (source i) := by simp [owner,aa]
    by_cases only : ∀ x ∈ n, x = marker (owner hit i)
    · refine ⟨base (source i),small ?_,fun x hx => ?_,fun x hx => ?_⟩
      · have le := nn hy
        have eq := only y hy
        have bb := Nat.left_le_pair (owner hit i) 0
        change owner hit i ≤ marker (owner hit i) at bb
        omega
      · rw [base_eq]
        exact co ▸ (keep x hx).1
      · rw [base_eq]
        exact fun h => h (co ▸ only x hx)
    · push Not at only
      obtain ⟨x,hx,ne⟩ := only
      have he : x ∈ extra hit q i := by
        by_contra no
        exact drop x hx ⟨ne,no⟩
      simp only [extra,aa,ite_true] at he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
      have ex := nn hx
      have el := Nat.left_le_pair (owner hit i) (Nat.pair (stage i) a + 1)
      have er := Nat.right_le_pair (owner hit i) (Nat.pair (stage i) a + 1)
      have tl := Nat.left_le_pair (stage i) a
      unfold entry at ex
      unfold base at co
      have e_bound : source i < M+1 := by omega
      have t_bound : stage i < M+1 := by omega
      have pair_bound := (Nat.pair_lt_pair_left _ e_bound).trans (Nat.pair_lt_pair_right _ t_bound)
      have form := active_id aa
      unfold trial at form
      refine ⟨i,?_,keep,drop⟩
      change i < 2*Nat.pair (M+1) (M+1)+2*(M+1)+2
      omega

end RobustTelltales.Columns

end

section

namespace RobustTelltales.Columns
open Finset MemorylessOracle

theorem block_read (q c t x : ℕ) : x ∈ block q c t ↔
    x.unpair.1 = c ∧ x.unpair.2 ≠ 0 ∧ (x.unpair.2-1).unpair.1=t ∧ (x.unpair.2-1).unpair.2<q := by
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    simpa [entry] using Finset.mem_range.mp ha
  · rintro ⟨hc,hz,ht,ha⟩
    refine Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr ha,?_⟩
    simp only [entry,←hc,←ht,Nat.pair_unpair,Nat.sub_add_cancel (Nat.pos_of_ne_zero hz),Nat.pair_unpair]

theorem prim_active {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) : Primrec (active hit) := by
  let hhalf := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  let hdecode := Primrec.unpair.comp hhalf
  let odd := Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)
  exact Primrec.and.comp odd (h.comp (Primrec.fst.comp hdecode) (Primrec.snd.comp hdecode))

theorem prim_owner {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) : Primrec (owner hit) := by
  let hhalf := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  let he := Primrec.fst.comp (Primrec.unpair.comp hhalf)
  exact Primrec.cond (prim_active h) (Primrec.nat_mul.comp (Primrec.const 2) he) Primrec.id

theorem prim_language {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) (q : ℕ) :
    PrimrecRel (fun i x => x ∈ language hit q i) := by
  let i := @Primrec.fst ℕ ℕ _ _
  let x := @Primrec.snd ℕ ℕ _ _
  let co := (prim_owner h).comp i
  let clock := Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp i (Primrec.const 2)))
  let xy := Primrec.unpair.comp x
  let tag := Primrec.snd.comp xy
  let ta := Primrec.unpair.comp (Primrec.nat_sub.comp tag (Primrec.const 1))
  have mark := (Primrec.eq.comp x (Primrec₂.natPair.comp co (Primrec.const 0))).not
  have on := Primrec.eq.comp ((prim_active h).comp i) (Primrec.const true)
  have inside := (Primrec.eq.comp (Primrec.fst.comp xy) co).and (
    (Primrec.eq.comp tag (Primrec.const 0)).not.and (
    (Primrec.eq.comp (Primrec.fst.comp ta) clock).and (
    Primrec.nat_lt.comp (Primrec.snd.comp ta) (Primrec.const q))))
  apply (mark.and (on.and inside).not).of_eq
  rintro ⟨idx,pt⟩
  change (pt ≠ marker (owner hit idx) ∧ ¬ (active hit idx = true ∧
    pt.unpair.1 = owner hit idx ∧ pt.unpair.2 ≠ 0 ∧ (pt.unpair.2-1).unpair.1=stage idx ∧ (pt.unpair.2-1).unpair.2<q)) ↔ _
  cases aa : active hit idx <;> simp [language,extra,aa,block_read]

theorem presentation {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) (q : ℕ) : DecidablePresentation (language hit q) := by
  obtain ⟨d,pr⟩ := prim_language h q
  refine ⟨fun z => @decide _ (d z.unpair),pr.to_comp.comp Computable.unpair,?_⟩
  intro i x
  simp

theorem prim_top : Primrec top := Primrec.list_foldr Primrec.id (Primrec.const 0)
  (Primrec.to₂ (Primrec.comp Primrec.nat_max (Primrec.snd : Primrec (fun a : List ℕ × (ℕ × ℕ) => a.2))))

theorem sample_decidable {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) (q : ℕ) :
    PrimrecRel (fun (p n : List ℕ) => ∃ i, fits (language hit q) p n i) := by
  let pos := (prim_language h q).swap.forall_mem_list
  let neg := (prim_language h q).swap.not.forall_mem_list
  let pn := Primrec.unpair.comp (@Primrec.snd ℕ ℕ _ _)
  let positives := (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp pn)
  let negatives := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp pn)
  have fitsP : PrimrecRel (fun i (z : ℕ) => fits (language hit q)
      (Denumerable.ofNat (List ℕ) z.unpair.1) (Denumerable.ofNat (List ℕ) z.unpair.2) i) :=
    (pos.comp positives Primrec.fst).and (neg.comp negatives Primrec.fst)
  let m := Primrec.succ.comp (Primrec.nat_max.comp (prim_top.comp (@Primrec.fst (List ℕ) (List ℕ) _ _)) (prim_top.comp Primrec.snd))
  let double := fun {f : List ℕ × List ℕ → ℕ} (hf : Primrec f) => Primrec.nat_mul.comp (Primrec.const 2) hf
  let bound := Primrec.nat_add.comp (Primrec.nat_add.comp (double (Primrec₂.natPair.comp m m)) (double m)) (Primrec.const 2)
  let code := Primrec₂.natPair.comp (Primrec.encode.comp (@Primrec.fst (List ℕ) (List ℕ) _ _)) (Primrec.encode.comp Primrec.snd)
  apply (fitsP.exists_lt.comp bound code).of_eq
  rintro ⟨p,n⟩
  simpa [sampleBound] using (finite_search (hit:=hit) q p n).symm

end RobustTelltales.Columns

end

section

namespace RobustTelltales.Columns
open Nat.Partrec.Code MemorylessOracle Set

def clock (t e : ℕ) := (evaln t (Denumerable.ofNat Nat.Partrec.Code e.unpair.1) e.unpair.2).isSome

def firstHit (e t : ℕ) := clock t e && (decide (t=0) || !clock (t-1) e)

theorem clock_effective : Primrec₂ clock := by
  let xy := Primrec.unpair.comp (@Primrec.snd ℕ ℕ _ _)
  let code := (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp xy)
  exact Primrec.option_isSome.comp (primrec_evaln.comp ((Primrec.fst.pair code).pair (Primrec.snd.comp xy)))

theorem first_effective : Primrec₂ firstHit := by
  let a := @Primrec.fst ℕ ℕ _ _
  let b := @Primrec.snd ℕ ℕ _ _
  exact Primrec.and.comp (clock_effective.comp b a) (Primrec.or.comp
    (Primrec.eq.decide.comp b (Primrec.const 0))
    (Primrec.not.comp (clock_effective.comp (Primrec.nat_sub.comp b (Primrec.const 1)) a)))

theorem clock_mono {s t : ℕ} (le : s ≤ t) (e : ℕ) (yes : clock s e = true) : clock t e = true := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp yes
  exact Option.isSome_iff_exists.mpr ⟨r,evaln_mono le hr⟩

theorem first_iff (e t : ℕ) : firstHit e t = true ↔ clock t e = true ∧ ∀ s < t, clock s e = false := by
  simp only [firstHit,Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨yes,h⟩
    refine ⟨yes,fun s lt => ?_⟩
    rcases h with rfl|no
    · omega
    · exact Bool.eq_false_iff.mpr (fun good => Bool.noConfusion (no.symm.trans (clock_mono (by omega) e good)))
  · rintro ⟨yes,h⟩
    exact ⟨yes,or_iff_not_imp_left.mpr (fun ne => h _ (by omega))⟩

theorem first_unique (e t s : ℕ) (a : firstHit e t = true) (b : firstHit e s = true) : t=s := by
  obtain ⟨ht,nt⟩ := (first_iff _ _).1 a
  obtain ⟨hs,ns⟩ := (first_iff _ _).1 b
  rcases lt_trichotomy t s with h|h|h
  · exact False.elim (by simpa [ht] using ns t h)
  · exact h
  · exact False.elim (by simpa [hs] using nt s h)

theorem halts_iff_clock (e) : (eval (Denumerable.ofNat Nat.Partrec.Code e.unpair.1) e.unpair.2).Dom ↔ ∃ t,clock t e = true := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,ht⟩ := evaln_complete.mp hr
    exact ⟨t,Option.isSome_iff_exists.mpr ⟨r,ht⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ht
    exact Part.dom_iff_mem.mpr ⟨r,evaln_sound hr⟩

theorem selector_computes_halting (q : ℕ) (hq : 0 < q) (O : ℕ →. ℕ)
    (sel : Selects O q (language firstHit q)) : Rel O halts := by
  classical
  obtain ⟨b,hb,bd⟩ := (selector_iff (presentation first_effective q) O q).1 sel
  let query (z : ℕ) := bif clock z.unpair.1 z.unpair.2 then 1 else 0
  have decideClock : Computable query := Computable.cond (clock_effective.to_comp.to₂.comp
    (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair))
    (Computable.const 1) (Computable.const 0)
  let baseC : Computable base := Primrec.nat_mul.to_comp.to₂.comp (Computable.const 2) Computable.id
  apply (rel_comp (rel_of_comp decideClock) (rel_pair (rel_comp hb (rel_of_comp baseC)) (rel_of_comp Computable.id))).of_eq
  intro e
  have test : clock (b (base e)) e = true ↔ ∃ t, clock t e = true := by
    refine ⟨fun h => ⟨_,h⟩,?_⟩
    intro has
    let t := Nat.find has
    have yes : clock t e = true := Nat.find_spec has
    have first : firstHit e t = true := (first_iff e t).2 ⟨yes,fun s lt => Bool.eq_false_iff.mpr (Nat.find_min has lt)⟩
    obtain ⟨T,tt,bound⟩ := bd (base e)
    exact clock_mono (bound_stage first hq tt bound) _ yes
  change Part.some (query (Nat.pair (b (base e)) e)) = Part.some (halts e)
  by_cases yes : clock (b (base e)) e = true
  · simp [query,yes,halts,(halts_iff_clock e).2 (test.1 yes)]
  · simp [query,Bool.eq_false_iff.mpr yes,halts]
    exact fun he => yes (test.2 ((halts_iff_clock e).1 he))

theorem proper (q i) : language firstHit q i ≠ Set.univ := by
  intro eq
  have h : marker (owner firstHit i) ∈ language firstHit q i := eq.symm ▸ Set.mem_univ _
  exact h.1 rfl

theorem infinite_common (q i j) : ((language firstHit q i) ∩ (language firstHit q j)).Infinite := by
  let c := max (owner firstHit i) (owner firstHit j)+1
  let f (n : ℕ) := Nat.pair c n
  have inj : Function.Injective f := fun x y h => by simpa [f] using congrArg (fun n : ℕ => n.unpair.2) h
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  constructor
  · by_contra no
    have e := same_column no
    simp [f,c] at e
    omega
  · by_contra no
    have e := same_column no
    simp [f,c] at e
    omega

theorem indexed_injective (q : ℕ) (pos : 0<q) : Function.Injective (language firstHit q) := by
  intro i j eq
  have absent (v : ℕ) : marker (owner firstHit v) ∉ language firstHit q v := fun h => h.1 rfl
  have co : owner firstHit i = owner firstHit j := by
    have h := same_column (eq ▸ absent i)
    change (Nat.pair (owner firstHit i) 0).unpair.1 = _ at h
    simpa only [Nat.unpair_pair] using h
  have separate (i j : ℕ) (eq : language firstHit q i = language firstHit q j)
      (aa : active firstHit i = true) (bb : active firstHit j = false) : False := by
    let x := entry (owner firstHit i) (stage i) 0
    have markerFree : x ≠ marker (owner firstHit j) := by
      intro e
      have z := congrArg (fun n : ℕ => n.unpair.2) e
      simp [x,entry,marker] at z
    have yes : x ∈ language firstHit q j := ⟨markerFree,by simp [extra,bb]⟩
    have no : x ∉ language firstHit q i := fun h => h.2 (by
      simp only [extra,aa,ite_true]
      exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr pos,rfl⟩)
    exact no (eq.symm ▸ yes)
  cases a : active firstHit i <;> cases b : active firstHit j
  · simpa [owner,a,b] using co
  · exact (separate j i eq.symm b a).elim
  · exact (separate i j eq a b).elim
  · exact unicity first_unique a b co

theorem minimal_tell {q L i} (minimal : ¬ ∃ j,L j ⊂ L i) (T : Finset ℕ) :
    Tell q L i T ↔ (↑T : Set ℕ) ⊆ L i :=
  ⟨fun h => h.1,fun h => ⟨h,fun j less => (minimal ⟨j,less⟩).elim⟩⟩

/-- A computable consistency oracle already decides full realizability of any
finite labeled sample, yet every completed selector computes ordinary halting. -/
theorem sharp_example (k : ℕ) :
    ∃ L : ℕ → Set ℕ, DecidablePresentation L ∧ Function.Injective L ∧ (∀ i,L i ≠ Set.univ) ∧
      (∀ i j,(L i ∩ L j).Infinite) ∧ Covering L ∧
      (∀ i,∃ T,Tell (2*k+1) L i T) ∧
      PrimrecRel (fun p n : List ℕ => ∃ i,fits L p n i) ∧
      ∀ O : ℕ →. ℕ, Selects O (2*k+1) L → Rel O halts := by
  exact ⟨_,presentation first_effective _,indexed_injective _ (by omega),proper _,infinite_common _,covering _ first_unique,
    promised _ first_unique,sample_decidable first_effective _,fun O => selector_computes_halting _ (by omega) O⟩

end RobustTelltales.Columns

end
