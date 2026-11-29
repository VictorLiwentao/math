module

public import SolvedProblems.MemorylessUpper
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Computability.Primrec.List

@[expose] public section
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
