module

public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Max
public import Mathlib.Computability.Primrec.List
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

section

namespace EffectiveTrivia
open Nat.Partrec.Code
def Unbounded (b : ℕ → ℕ) := ∀ k, ∃ n,k ≤ b n
def Minorant (g : ℕ → ℕ) :=
  ∃ b : ℕ → ℕ, Computable b ∧ Monotone b ∧ Unbounded b ∧ ∀ n,b n ≤ g n

def count (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if count b n + 1 ≤ b (n+1) ∧ (count b n+1)^2 ≤ n+1 then count b n+1 else count b n

theorem count_step (b : ℕ → ℕ) (n : ℕ) :
    count b (n+1) = count b n ∨ count b (n+1) = count b n+1 := by
  rw [count]; split <;> simp_all

theorem count_mono (b : ℕ → ℕ) : Monotone (count b) := monotone_nat_of_le_succ fun n =>
  (count_step b n).elim (fun h => h.ge) (fun h => h ▸ Nat.le_succ _)

theorem count_bounds {b : ℕ → ℕ} (mono : Monotone b) (n : ℕ) :
    count b n ≤ b n ∧ (count b n)^2 ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count]; split
    next h => exact h
    next => exact ⟨ih.1.trans (mono (Nat.le_succ n)),ih.2.trans (Nat.le_succ n)⟩

theorem count_unbounded {b : ℕ → ℕ} (mono : Monotone b) (unbounded : Unbounded b) : Unbounded (count b) := by
  intro k
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := unbounded (k+1)
    let n := max (max i j) ((k+1)^2)
    have kn : k ≤ count b n := hi.trans (count_mono b ((le_max_left i j).trans (le_max_left ..)))
    have bn : k+1 ≤ b (n+1) := hj.trans (mono (((le_max_right i j).trans (le_max_left ..)).trans (Nat.le_succ n)))
    have sq : (k+1)^2 ≤ n+1 := (le_max_right ..).trans (Nat.le_succ n)
    refine ⟨n+1,?_⟩
    obtain eq|lt := eq_or_lt_of_le kn
    · rw [count,←eq]
      simp [bn,sq]
    · exact lt.trans_le (count_mono b (Nat.le_succ n))

theorem count_effective {b : ℕ → ℕ} (hb : Computable b) : Computable (count b) := by
  let step (z : ℕ × (ℕ × ℕ)) :=
    if z.2.2+1 ≤ b (z.2.1+1) ∧ (z.2.2+1)^2 ≤ z.2.1+1 then z.2.2+1 else z.2.2
  let p := @Computable.snd ℕ (ℕ × ℕ) _ _
  let v := Computable.succ.comp (Computable.snd.comp p)
  let t := Computable.succ.comp (Computable.fst.comp p)
  let le := Primrec.nat_le.decide.to_comp.to₂
  let mul := Primrec.nat_mul.to_comp.to₂
  have pred := Primrec.and.to_comp.to₂.comp (le.comp v (hb.comp t)) (le.comp (mul.comp v v) t)
  have test := Computable.cond pred v (Computable.snd.comp p)
  have eff : Computable step := test.of_eq fun z => by simp [step,pow_two]
  apply (Computable.nat_rec (α:=ℕ) Computable.id (Computable.const 0) eff.to₂).of_eq
  intro n
  change Nat.rec 0 (fun k val => step (0,k,val)) n = count b n
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (0,n,_) = count b (n+1)
    rw [ih]
    rfl

noncomputable def haltedValue (e n : ℕ) : ℕ := by classical
  exact if h : (eval (Denumerable.ofNat Nat.Partrec.Code e) n).Dom then
    (eval (Denumerable.ofNat Nat.Partrec.Code e) n).get h else 0

noncomputable def diagonal (n : ℕ) : ℕ := n+1+
  (Finset.range (n+1)).sup (fun t => (Finset.range (t+1)).sup (fun e => haltedValue e t))

theorem diagonal_mono : Monotone diagonal := by
  intro n m le
  exact Nat.add_le_add (Nat.succ_le_succ le) (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ le)))

theorem diagonal_dominates {f : ℕ → ℕ} (h : Computable f) : ∃ e, ∀ n ≥ e, f n < diagonal n := by
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp h.partrec)
  refine ⟨Encodable.encode c,fun n hn => ?_⟩
  have hv : haltedValue (Encodable.encode c) n = f n := by
    simp [haltedValue,hc]
  have h1 := Finset.le_sup (f:=fun e => haltedValue e n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have h2 := Finset.le_sup (f:=fun t => (Finset.range (t+1)).sup (fun e => haltedValue e t))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have le := h1.trans h2
  rw [hv] at le
  exact le.trans_lt (Nat.lt_add_of_pos_left (Nat.succ_pos _))

theorem diagonal_large (n : ℕ) : n < diagonal n := (Nat.lt_succ_self n).trans_le (Nat.le_add_right _ _)

noncomputable def allowance (n : ℕ) := Nat.find (show ∃ t,n < diagonal t from ⟨n,diagonal_large n⟩)

theorem allowance_spec (n : ℕ) : n < diagonal (allowance n) := Nat.find_spec (show ∃ t,n < diagonal t from ⟨n,diagonal_large n⟩)

theorem allowance_mono : Monotone allowance := by
  intro n m le
  exact Nat.find_min' _ (le.trans_lt (allowance_spec m))

theorem allowance_unbounded : Unbounded allowance := by
  intro k
  refine ⟨diagonal k,?_⟩
  by_contra! small
  exact (not_lt_of_ge (diagonal_mono small.le)) (allowance_spec _)

theorem allowance_no_minorant : ¬ Minorant allowance := by
  rintro ⟨b,hb,_,unbounded,bd⟩
  have ex (j : ℕ) : ∃ n,j+1 ≤ b n := unbounded (j+1)
  let T (j : ℕ) := Nat.find (ex j)
  have cT : Computable T := by
    apply Computable.find
    refine ⟨inferInstance,?_⟩
    exact Primrec.nat_le.decide.to_comp.to₂.comp (Computable.succ.comp Computable.fst) (hb.comp Computable.snd)
  obtain ⟨e,dom⟩ := diagonal_dominates cT
  have rank : e < allowance (T e) := (Nat.find_spec (ex e)).trans (bd _)
  have least := Nat.find_min (show ∃ t,T e < diagonal t from ⟨_,diagonal_large _⟩) rank
  exact least (dom e le_rfl)

end EffectiveTrivia

end

section

namespace EffectiveTrivia
open Finset

def shown (P : ℕ → ℕ) (n : ℕ) := (range n).image P
def seen (P O : ℕ → ℕ) (n : ℕ) := shown P n ∪ shown O n

theorem shown_mono (P : ℕ → ℕ) : Monotone (shown P) :=
  fun _ _ le => Finset.image_subset_image (range_mono le)

theorem seen_mono (P O : ℕ → ℕ) : Monotone (seen P O) :=
  fun _ _ le => Finset.union_subset_union (shown_mono P le) (shown_mono O le)

theorem mem_shown {P : ℕ → ℕ} {n x : ℕ} : x ∈ shown P n ↔ ∃ i < n, P i=x := by
  simp [shown]

theorem shown_card (P : ℕ → ℕ) (n : ℕ) : (shown P n).card ≤ n :=
  (Finset.card_image_le).trans_eq (Finset.card_range n)

def ordinary (b : ℕ → ℕ) (i : ℕ) := count b (i+1) = count b i
instance (b : ℕ → ℕ) (i : ℕ) : Decidable (ordinary b i) := inferInstanceAs (Decidable (_ = _))
def ordinaryRounds (b : ℕ → ℕ) (n : ℕ) := (range n).filter (ordinary b)

theorem number_ordinary (b : ℕ → ℕ) (n : ℕ) : (ordinaryRounds b n).card + count b n = n := by
  induction n with
  | zero => simp [ordinaryRounds,count]
  | succ n ih =>
    change ((range (n+1)).filter (ordinary b)).card + _ = _
    rw [Finset.range_add_one,Finset.filter_insert]
    have fresh : n ∉ ordinaryRounds b n := by simp [ordinaryRounds]
    unfold ordinaryRounds at ih fresh
    rcases count_step b n with same | plus
    · rw [if_pos (show ordinary b n from same),Finset.card_insert_of_notMem fresh,same]
      omega
    · have no : ¬ordinary b n := fun e => by unfold ordinary at e; omega
      rw [if_neg no,plus];omega

def errorTerm (m : ℕ) := Nat.sqrt (2*m+4)+1

/-- The greedy player obtains membership in a protected set on every ordinary
round before a finite initial segment is exhausted. At exhaustion the other
player has had at most one opportunity per round to cover the remaining points. -/
theorem half_race {P O b : ℕ → ℕ} (mono : Monotone b) (T Good : Finset ℕ)
    (unique : ∀ i j,ordinary b i → ordinary b j → P i=P j → i=j)
    (locks : ∀ i,ordinary b i → ¬T ⊆ seen P O (i+1) → P i ∈ Good)
    (paid : ∀ n,T ⊆ seen P O n → T.card ≤ n + Good.card)
    (partOf : Good ⊆ T) : T.card ≤ 2*Good.card + errorTerm T.card := by
  classical
  have before (n) (open_ : ¬ T ⊆ seen P O n) : n ≤ Good.card + count b n := by
    let rounds := ordinaryRounds b n
    have inject : Set.InjOn P (↑rounds : Set ℕ) := by
      intro i hi j hj
      exact unique i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have into : rounds.image P ⊆ Good := by
      rintro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨lt,reg⟩ := mem_filter.mp hi
      exact locks i reg (fun h => open_ (h.trans (seen_mono P O (mem_range.mp lt))))
    have num := (Finset.card_image_of_injOn inject).symm.le.trans (Finset.card_le_card into)
    have cnt := number_ordinary b n
    change (ordinaryRounds b n).card ≤ Good.card at num
    omega
  let N := 2*T.card+4
  have byN : T ⊆ seen P O N := by
    by_contra bad
    have le := before N bad
    have cap := Finset.card_le_card partOf
    have sq := (count_bounds mono N).2
    change 2*T.card+4 ≤ Good.card+count b N at le
    have grow : T.card+3 ≤ count b N := by omega
    have mul := Nat.mul_self_le_mul_self grow
    change (count b N)^2 ≤ 2*T.card+4 at sq
    nlinarith
  have existsTime : ∃ t,T ⊆ seen P O t := ⟨N,byN⟩
  let n := Nat.find existsTime
  have cover : T ⊆ seen P O n := Nat.find_spec existsTime
  have nmax : n ≤ N := Nat.find_min' _ byN
  have use := paid n cover
  cases e : n with
  | zero => omega
  | succ t =>
    have open_ : ¬ T ⊆ seen P O t := Nat.find_min existsTime (by change t<n;omega)
    have num := before t open_
    have sq : (count b t)^2 ≤ 2*T.card+4 := (count_bounds mono t).2.trans (by change t≤N;omega)
    have bd := Nat.le_sqrt'.mpr sq
    unfold errorTerm
    omega

end EffectiveTrivia

end

section

namespace EffectiveTrivia
open Finset
abbrev History := List (ℕ × ℕ)
abbrev Rule := History → ℕ → ℕ
abbrev Presenter := History → ℕ

def inputList (s : History) := s.map Prod.fst
def outputList (s : History) := s.map Prod.snd
def used (s : History) := inputList s ++ outputList s

def play (A : Presenter) (G : Rule) : ℕ → History
  | 0 => []
  | n+1 => let h := play A G n; (A h,G h (A h))::h

def obs (A : Presenter) (G : Rule) (t : ℕ) := A (play A G t)
def gen (A : Presenter) (G : Rule) (t : ℕ) := G (play A G t) (obs A G t)

theorem play_length (A G n) : (play A G n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [play,ih]

theorem records (A G n) :
    (inputList (play A G n)).toFinset = shown (obs A G) n ∧
    (outputList (play A G n)).toFinset = shown (gen A G) n := by
  induction n with
  | zero => simp [play,inputList,outputList,shown]
  | succ n ih =>
    simp only [play,inputList,outputList,List.map_cons,List.toFinset_cons,shown,range_add_one,image_insert]
    exact ⟨congrArg _ ih.1,congrArg _ ih.2⟩

theorem used_now (A G n x) : x ∈ used (play A G n) ↔ x ∈ seen (obs A G) (gen A G) n := by
  change _ ↔ x ∈ _ ∪ _
  rw [←(records A G n).1,←(records A G n).2]
  simp [used]

def Fresh (G : Rule) := ∀ s a,G s a ≠ a ∧ G s a ∉ used s

theorem fresh_gen {A G} (fresh : Fresh G) (i : ℕ) :
    gen A G i ≠ obs A G i ∧ gen A G i ∉ seen (obs A G) (gen A G) i :=
  ⟨(fresh _ _).1,fun h => (fresh _ _).2 ((used_now ..).2 h)⟩

theorem gen_injective {A G} (fresh : Fresh G) : Function.Injective (gen A G) := by
  intro i j eq
  have no {i j : ℕ} (le : i<j) (e : gen A G i = gen A G j) : False :=
    (fresh_gen fresh j).2 (mem_union_right _ (mem_shown.mpr ⟨i,le,e⟩))
  exact le_antisymm (le_of_not_gt (fun lt => no lt eq.symm)) (le_of_not_gt (fun lt => no lt eq))

theorem play_comp {A G} (a : Computable A) (g : Computable₂ G) : Computable (play A G) := by
  let prev := Computable.snd.comp (@Computable.snd ℕ (ℕ × History) _ _)
  let x := a.comp prev
  let both := x.pair (g.comp prev x)
  have step := (Primrec.list_cons (α:=ℕ × ℕ)).to_comp.to₂.comp both prev
  apply (Computable.nat_rec (α:=ℕ) Computable.id (Computable.const ([]:History)) step.to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change (_,_)::_ = (_,_)::_
    rw [←ih]
    rfl

theorem input_prim : Primrec inputList :=
  Primrec.list_map Primrec.id (Primrec.fst.comp (@Primrec.snd History (ℕ × ℕ) _ _)).to₂
theorem output_prim : Primrec outputList :=
  Primrec.list_map Primrec.id (Primrec.snd.comp (@Primrec.snd History (ℕ × ℕ) _ _)).to₂
theorem used_prim : Primrec used := Primrec.list_append.comp input_prim output_prim

theorem listMem : PrimrecRel (fun (s : List ℕ) (n : ℕ) => n ∈ s) :=
  (Primrec.eq (α:=ℕ)).exists_mem_list.of_eq (fun _ _ => by simp)

theorem exists_pick {K : Set ℕ} (inf : K.Infinite) (s : List ℕ) : ∃ x,x ∈ K ∧ x ∉ s := by
  simpa using inf.exists_notMem_finset s.toFinset

noncomputable def pick (K : Set ℕ) (inf : K.Infinite) (s : List ℕ) : ℕ := by
  classical exact Nat.find (exists_pick inf s)

theorem pick_spec {K : Set ℕ} (inf : K.Infinite) (s : List ℕ) :
    pick K inf s ∈ K ∧ pick K inf s ∉ s := by
  classical exact Nat.find_spec (exists_pick inf s)

theorem pick_le {K : Set ℕ} (inf : K.Infinite) (s : List ℕ) {x} (hx : x∈K) (free : x∉s) :
    pick K inf s ≤ x := by classical exact Nat.find_min' _ ⟨hx,free⟩

theorem pick_comp {K : Set ℕ} (inf : K.Infinite) (hK : ComputablePred (·∈K)) :
    Computable (pick K inf) := by
  classical
  apply Computable.find
  refine ⟨inferInstance,?_⟩
  have yes := hK.decide.comp (@Computable.snd (List ℕ) ℕ _ _)
  have miss := Primrec.not.to_comp.comp (listMem.decide.to_comp)
  exact (Primrec.and.to_comp.to₂.comp yes miss).of_eq fun _ => by simp

noncomputable def sweeper (K J : Set ℕ) (hi : K.Infinite) (hj : J.Infinite) (b : ℕ → ℕ) (s : History) (a : ℕ) :=
  if ordinary b s.length then pick K hi (a::used s) else pick J hj (a::used s)

theorem sweep_fresh (K J hi hj b) : Fresh (sweeper K J hi hj b) := by
  intro s a
  unfold sweeper
  split <;> simpa only [List.mem_cons,not_or] using (pick_spec (K:=_) (by assumption) (a::used s)).2

theorem normal_comp {b : ℕ → ℕ} (hb : Computable b) : Computable (fun n => decide (ordinary b n)) :=
  Primrec.eq.decide.to_comp.to₂.comp ((count_effective hb).comp Computable.succ) (count_effective hb)

theorem sweep_comp {K J : Set ℕ} (hi : K.Infinite) (hj : J.Infinite)
    (hk : ComputablePred (·∈K)) (hc : ComputablePred (·∈J)) {b : ℕ → ℕ} (hb : Computable b) :
    Computable₂ (sweeper K J hi hj b) := by
  let h := @Computable.fst History ℕ _ _
  let arg := Primrec.list_cons.to_comp.to₂.comp Computable.snd (used_prim.to_comp.comp h)
  exact (Computable.cond ((normal_comp hb).comp (Primrec.list_length.to_comp.comp h))
    ((pick_comp hi hk).comp arg) ((pick_comp hj hc).comp arg)).of_eq fun ⟨s,a⟩ => by simp [sweeper]

end EffectiveTrivia

end

section

namespace EffectiveTrivia
open Finset Set Classical
noncomputable def segment (K : Set ℕ) (n : ℕ) := (Finset.range n).filter (·∈K)

theorem in_segment {K : Set ℕ} {n x : ℕ} : x ∈ segment K n ↔ x<n ∧ x∈K := by simp [segment]

theorem card_split (T U W : Finset ℕ) (cover : T ⊆ U ∪ W) :
    T.card ≤ (T.filter (·∈U)).card + W.card := by
  classical
  have inc : T ⊆ T.filter (·∈U) ∪ W := by
    intro z h
    exact (Finset.mem_union.mp (cover h)).elim
      (fun u => Finset.mem_union_left _ (mem_filter.mpr ⟨h,u⟩)) (Finset.mem_union_right _)
  exact (Finset.card_le_card inc).trans (Finset.card_union_le ..)

theorem sweep_prefix {K J : Set ℕ} (hi : K.Infinite) (hj : J.Infinite) (A : Presenter)
    {b : ℕ → ℕ} (mono : Monotone b) (n : ℕ) :
    let G := sweeper K J hi hj b
    let T := segment K n
    T.card ≤ 2*(T.filter (· ∈ Set.range (gen A G))).card + errorTerm T.card := by
  classical
  let G := sweeper K J hi hj b
  let T := segment K n
  change T.card ≤ 2*(T.filter (·∈Set.range (gen A G))).card + errorTerm T.card
  apply half_race (P:=gen A G) (O:=obs A G) mono T _ (fun _ _ _ _ eq => gen_injective (A:=A) (sweep_fresh K J hi hj b) eq) _ _ (filter_subset ..)
  · intro i reg open_
    obtain ⟨x,hx,free⟩ := Finset.not_subset.mp open_
    have free' : x ∉ (obs A G i)::used (play A G i) := by
      intro h
      apply free
      rcases List.mem_cons.mp h with eq|prev
      · exact mem_union_right _ (mem_shown.mpr ⟨i,Nat.lt_succ_self _,eq.symm⟩)
      · have now := (used_now A G i x).1 prev
        have inc : seen (obs A G) (gen A G) i ⊆ seen (gen A G) (obs A G) (i+1) := by
          simpa only [seen,Finset.union_comm] using (seen_mono (obs A G) (gen A G) (Nat.le_succ i))
        exact inc now
    have y : gen A G i = pick K hi (obs A G i :: used (play A G i)) := by
      change (if ordinary b (play A G i).length then _ else _) = _
      rw [play_length,if_pos reg]
    refine mem_filter.mpr ⟨?_,Set.mem_range_self _⟩
    rw [y]
    exact in_segment.mpr ⟨(pick_le hi _ (in_segment.mp hx).2 free').trans_lt (in_segment.mp hx).1,(pick_spec ..).1⟩
  · intro t done_
    have inc : T ⊆ T.filter (·∈Set.range (gen A G)) ∪ shown (obs A G) t := by
      intro x hx
      rcases mem_union.mp (done_ hx) with hg|ho
      · obtain ⟨i,_,eq⟩ := mem_shown.mp hg
        exact mem_union_left _ (mem_filter.mpr ⟨hx,⟨i,eq⟩⟩)
      · exact mem_union_right _ ho
    have le := (Finset.card_le_card inc).trans (Finset.card_union_le ..)
    have co := shown_card (obs A G) t
    omega

def exceptionalRounds (b : ℕ → ℕ) (n : ℕ) := (range n).filter (fun i => ¬ordinary b i)

theorem number_extra (b : ℕ → ℕ) (n : ℕ) : (exceptionalRounds b n).card = count b n := by
  have all := Finset.card_filter_add_card_filter_not (s:=range n) (ordinary b)
  simp only [Finset.card_range] at all
  have ord := number_ordinary b n
  unfold ordinaryRounds at ord
  unfold exceptionalRounds
  omega

theorem sweeps_all {K J : Set ℕ} (hi : K.Infinite) (hj : J.Infinite) {b : ℕ → ℕ}
    (mono : Monotone b) (un : Unbounded b) (A : Presenter)
    (clean : Disjoint (Set.range (obs A (sweeper K J hi hj b))) J) :
    J ⊆ Set.range (gen A (sweeper K J hi hj b)) := by
  classical
  let G := sweeper K J hi hj b
  intro x xJ
  by_contra miss
  obtain ⟨t,bt⟩ := count_unbounded mono un (x+2)
  let R := exceptionalRounds b t
  have inj := gen_injective (A:=A) (sweep_fresh K J hi hj b)
  have inc : R.image (gen A G) ⊆ Finset.range (x+1) := by
    rintro z hz
    obtain ⟨i,reg,rfl⟩ := mem_image.mp hz
    have r := (mem_filter.mp reg).2
    have no : x ∉ (obs A G i)::used (play A G i) := by
      intro h
      have freshObs : ∀ i, obs A G i ≠ x := fun j eq => Set.disjoint_left.mp clean ⟨j,eq⟩ xJ
      rcases List.mem_cons.mp h with eq|prev
      · exact freshObs i eq.symm
      · rcases mem_union.mp ((used_now ..).mp prev) with o|g
        · obtain ⟨j,_,eq⟩ := mem_shown.mp o
          exact freshObs j eq
        · obtain ⟨j,_,eq⟩ := mem_shown.mp g
          exact miss ⟨j,eq⟩
    have y : gen A G i = pick J hj (obs A G i :: used (play A G i)) := by
      change (if ordinary b (play A G i).length then _ else _) = _
      rw [play_length,if_neg r]
    exact mem_range.mpr (Nat.lt_succ_of_le (y ▸ pick_le hj _ xJ no))
  have le := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ inj,Finset.card_range,number_extra] at le
  omega

end EffectiveTrivia

end

section

namespace EffectiveTrivia
open Finset Set Classical

noncomputable def racer (K : Set ℕ) (hi : K.Infinite) (s : History) :=
  if ordinary id s.length then pick K hi (used s) else pick K hi (inputList s)

theorem racer_comp {K : Set ℕ} (hi : K.Infinite) (hk : ComputablePred (·∈K)) : Computable (racer K hi) := by
  have c := pick_comp hi hk
  exact (Computable.cond ((normal_comp Computable.id).comp Primrec.list_length.to_comp)
    (c.comp used_prim.to_comp) (c.comp input_prim.to_comp)).of_eq fun s => by simp [racer]

theorem obs_fresh {K : Set ℕ} (hi : K.Infinite) (G : Rule) (t : ℕ) :
    let A := racer K hi
    obs A G t ∈ K ∧ obs A G t ∉ shown (obs A G) t := by
  let A := racer K hi
  change _ ∧ _
  rw [←(records A G t).1]
  simp only [List.mem_toFinset]
  change obs A G t ∈ K ∧ obs A G t ∉ inputList (play A G t)
  by_cases r : ordinary id (play A G t).length
  · have v : obs A G t = pick K hi (used (play A G t)) := ite_eq_left r
    exact ⟨v ▸ (pick_spec hi _).1,fun h => (pick_spec hi (used (play A G t))).2
      (List.mem_append_left _ (v ▸ h))⟩
  · have v : obs A G t = pick K hi (inputList (play A G t)) := ite_eq_right r
    exact ⟨v ▸ (pick_spec hi _).1,v ▸ (pick_spec hi _).2⟩

theorem obs_injective {K : Set ℕ} (hi : K.Infinite) (G : Rule) :
    Function.Injective (obs (racer K hi) G) := by
  intro i j eq
  have no {i j : ℕ} (le : i<j) (e : obs (racer K hi) G i = obs (racer K hi) G j) : False :=
    (obs_fresh hi G j).2 (mem_shown.mpr ⟨i,le,e⟩)
  exact le_antisymm (le_of_not_gt fun lt => no lt eq.symm) (le_of_not_gt fun lt => no lt eq)

theorem race_exhausts {K : Set ℕ} (hi : K.Infinite) (G : Rule) : Set.range (obs (racer K hi) G)=K := by
  let A := racer K hi
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact (obs_fresh hi G i).1
  · intro x hx
    by_contra miss
    obtain ⟨t,hi'⟩ := count_unbounded (b:=id) monotone_id (fun k => ⟨k,le_rfl⟩) (x+2)
    have inc : (exceptionalRounds id t).image (obs A G) ⊆ range (x+1) := by
      intro y hy
      obtain ⟨i,ex,rfl⟩ := mem_image.mp hy
      have r := (mem_filter.mp ex).2
      have free : x ∉ inputList (play A G i) := by
        intro h
        have h' := List.mem_toFinset.mpr h
        rw [(records ..).1] at h'
        obtain ⟨j,_,eq⟩ := mem_shown.mp h'
        exact miss ⟨j,eq⟩
      have v : obs A G i = pick K hi (inputList (play A G i)) := by
        change (if ordinary id (play A G i).length then _ else _) = _
        rw [play_length,if_neg r]
      exact mem_range.mpr (Nat.lt_succ_of_le (v ▸ pick_le hi _ hx free))
    have le := Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ (obs_injective hi G),card_range,number_extra] at le
    omega

theorem race_cap {K : Set ℕ} (hi : K.Infinite) (G : Rule) (fresh : Fresh G) (n : ℕ) :
    let A := racer K hi
    let T := segment K n
    2*(T.filter (· ∈ Set.range (gen A G))).card ≤ T.card + errorTerm T.card := by
  classical
  let A := racer K hi
  let T := segment K n
  let Good := T.filter (· ∉ Set.range (gen A G))
  have race : T.card ≤ 2*Good.card + errorTerm T.card := by
    apply half_race (P:=obs A G) (O:=gen A G) (b:=id) monotone_id T _
      (fun _ _ _ _ h => obs_injective hi G h) _ _ (filter_subset ..)
    · intro i reg incomplete
      obtain ⟨x,hx,free⟩ := Finset.not_subset.mp incomplete
      have free' : x ∉ used (play A G i) := fun h => free ((seen_mono _ _ (Nat.le_succ i)) ((used_now ..).1 h))
      have v : obs A G i = pick K hi (used (play A G i)) := by
        change (if ordinary id (play A G i).length then _ else _) = _
        rw [play_length,if_pos reg]
      refine mem_filter.mpr ⟨in_segment.mpr ⟨v ▸ (pick_le hi _ (in_segment.mp hx).2 free').trans_lt (in_segment.mp hx).1,(obs_fresh hi G i).1⟩,?_⟩
      rintro ⟨j,eq⟩
      rcases lt_trichotomy j i with lt|rfl|lt
      · have used' := (used_now ..).2 (mem_union_right (shown (obs A G) i) (mem_shown.mpr ⟨j,lt,eq⟩))
        exact (pick_spec hi _).2 (v ▸ used')
      · exact (fresh_gen fresh _).1 eq
      · exact (fresh_gen fresh j).2 (mem_union_left _ (mem_shown.mpr ⟨i,lt,eq.symm⟩))
    · intro t full
      have inc : T ⊆ shown (gen A G) t ∪ Good := by
        intro x hx
        by_cases out : x ∈ Set.range (gen A G)
        · obtain ⟨j,rfl⟩ := out
          by_cases early : j<t
          · exact mem_union_left _ (mem_shown.mpr ⟨j,early,rfl⟩)
          · exact False.elim ((fresh_gen fresh j).2 ((seen_mono _ _ (Nat.le_of_not_gt early)) (full hx)))
        · exact mem_union_right _ (mem_filter.mpr ⟨hx,out⟩)
      have le := (Finset.card_le_card inc).trans (card_union_le ..)
      have ct := shown_card (gen A G) t
      change T.card ≤ t+Good.card
      omega
  have total := Finset.card_filter_add_card_filter_not (s:=T) (fun x => x ∈ Set.range (gen A G))
  change _ + Good.card = T.card at total
  change 2*(T.filter (·∈Set.range (gen A G))).card ≤ T.card + errorTerm T.card
  omega

end EffectiveTrivia

end

section

namespace EffectiveTrivia
open Classical Finset
def Late (p : ℕ → Prop) := ∃ N,∀ n ≥ N,p n
theorem Late.join {p q : ℕ → Prop} : Late p → Late q → Late (fun n => p n ∧ q n) := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  exact ⟨max i j,fun n hn => ⟨hi n ((le_max_left ..).trans hn),hj n ((le_max_right ..).trans hn)⟩⟩
theorem Late.mono {p q : ℕ → Prop} (h : Late p) (imp : ∀ n,p n → q n) : Late q := by
  obtain ⟨N,h⟩ := h
  exact ⟨N,fun n hn => imp n (h n hn)⟩

noncomputable def mass (K : Set ℕ) (n : ℕ) : ℝ := (segment K n).card

/-- Error in the initial-segment count divided by the count in the ambient
valuable language tends to zero. Both counts use the same ordered cutoff. -/
def ExactDensity (K W : Set ℕ) (a : ℝ) := ∀ ε : ℝ, 0<ε →
  Late (fun n => (a-ε)*mass W n ≤ mass K n ∧ mass K n ≤ (a+ε)*mass W n)

def Coverage (outputs W : Set ℕ) (r : ℝ) := ∀ ε : ℝ, 0<ε →
  Late (fun n => (r-ε)*mass W n ≤ mass (outputs∩W) n)

theorem count_grows {K : Set ℕ} (inf : K.Infinite) (k : ℕ) : Late (fun n => k ≤ (segment K n).card) := by
  obtain ⟨S,sub,card⟩ := inf.exists_subset_card_eq k
  refine ⟨S.sup id + 1,fun n hn => card ▸ Finset.card_le_card ?_⟩
  intro x hx
  exact in_segment.mpr ⟨(Nat.lt_succ_of_le (Finset.le_sup (f:=id) hx)).trans_le hn,sub hx⟩

theorem small_error (d m : ℕ) (big : (4*d+4)^2 ≤ m) : d * errorTerm m ≤ m := by
  let y := Nat.sqrt (2*m+4)
  have hy : 4*d+4 ≤ y := Nat.le_sqrt'.mpr (by omega)
  have yy : y*y ≤ 2*m+4 := Nat.sqrt_le _
  have mult := Nat.mul_le_mul_right (y+1) hy
  change d*(y+1) ≤ m
  nlinarith

theorem negligible {K W : Set ℕ} (inf : K.Infinite) (sub : K ⊆ W) (C : ℕ) (ε : ℝ) (pos : 0<ε) :
    Late (fun n => (errorTerm (segment K n).card : ℝ) + C ≤ ε*mass W n) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt pos
  let d := 2*(k+1)
  apply ((count_grows inf ((4*d+4)^2)).join (count_grows inf (d*C))).mono
  intro n ⟨big,cc⟩
  have s := small_error d _ big
  have mono : (segment K n).card ≤ (segment W n).card := Finset.card_le_card (fun x hx =>
    in_segment.mpr ⟨(in_segment.mp hx).1,sub (in_segment.mp hx).2⟩)
  have both : (k+1)*(errorTerm (segment K n).card+C) ≤ (segment W n).card := by
    dsimp [d] at s cc
    nlinarith
  have real : ((k:ℝ)+1)*((errorTerm (segment K n).card : ℝ)+C) ≤ mass W n := by unfold mass; exact_mod_cast both
  have pos' : (0:ℝ)<(k:ℝ)+1 := by positivity
  have h := (div_lt_iff₀ pos').mp hk
  have nonneg : 0 ≤ (errorTerm (segment K n).card : ℝ)+C := by positivity
  nlinarith [mul_le_mul_of_nonneg_right real pos.le,mul_le_mul_of_nonneg_right h.le nonneg]

theorem part_mass (K W P : Set ℕ) (sub : K ⊆ W) (n : ℕ) :
    mass (P∩K) n + mass (P∩(W\K)) n = mass (P∩W) n := by
  have split : segment (P∩W) n = segment (P∩K) n ∪ segment (P∩(W\K)) n := by
    ext x
    simp only [in_segment,Set.mem_inter_iff,Set.mem_diff,mem_union]
    by_cases mem : x∈K <;> grind
  have dis : Disjoint (segment (P∩K) n) (segment (P∩(W\K)) n) :=
    Finset.disjoint_left.mpr (fun _ a b => (in_segment.mp b).2.2.2 (in_segment.mp a).2.2)
  unfold mass
  rw [split,Finset.card_union_of_disjoint dis,Nat.cast_add]

theorem whole_mass (K W : Set ℕ) (sub : K ⊆ W) (n : ℕ) : mass K n + mass (W\K) n = mass W n := by
  simpa using part_mass K W Set.univ sub n

theorem sub_mass (K : Set ℕ) (P : ℕ → ℕ) (n : ℕ) :
    segment (Set.range P ∩ K) n = (segment K n).filter (·∈Set.range P) := by
  ext x
  simp [in_segment,and_left_comm,and_comm,and_assoc]

theorem high_coverage {K W} (hi : K.Infinite) (hj : (W\K).Infinite) (sub : K⊆W) {b : ℕ → ℕ}
    (mono : Monotone b) (un : Unbounded b) {a : ℝ} (den : ExactDensity K W a) (A : Presenter)
    (inside : Set.range (obs A (sweeper K (W\K) hi hj b)) ⊆ K) :
    Coverage (Set.range (gen A (sweeper K (W\K) hi hj b))) W (1-a/2) := by
  classical
  let G := sweeper K (W\K) hi hj b
  let P := Set.range (gen A G)
  have sect : W\K ⊆ P := sweeps_all hi hj mono un A
    (Set.disjoint_left.mpr fun _ x y => y.2 (inside x))
  intro ε pos
  apply ((den ε pos).join (negligible hi sub 0 ε pos)).mono
  intro n ⟨hd,err⟩
  have wg := whole_mass K W sub n
  have gp := part_mass K W P sub n
  rw [Set.inter_eq_right.mpr sect] at gp
  have r := sweep_prefix hi hj A mono n
  change (segment K n).card ≤ 2*((segment K n).filter (·∈P)).card + errorTerm (segment K n).card at r
  rw [←sub_mass] at r
  have cr : mass K n ≤ 2*mass (P∩K) n + (errorTerm (segment K n).card : ℝ) := by unfold mass; exact_mod_cast r
  change (1-a/2-ε)*mass W n ≤ mass (P∩W) n
  push_cast at err
  nlinarith [hd.2]

end EffectiveTrivia

end

section

namespace EffectiveTrivia
open Finset Classical

noncomputable def trivia (K : Set ℕ) (p : ℕ → ℕ) (t : ℕ) := ((range t).filter (fun i => p i ∉ K)).card

theorem trivia_mono (K p) : Monotone (trivia K p) := fun _ _ le =>
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono le))

theorem trivia_comp {K : Set ℕ} (hk : ComputablePred (·∈K)) {p : ℕ → ℕ} (hp : Computable p) :
    Computable (trivia K p) := by
  classical
  let prev := @Computable.snd ℕ (ℕ × ℕ) _ _
  let test := hk.decide.comp (hp.comp (Computable.fst.comp prev))
  let val := Computable.snd.comp prev
  have step := Computable.cond test val (Computable.succ.comp val)
  apply (Computable.nat_rec (α:=ℕ) Computable.id (Computable.const 0) step.to₂).of_eq
  intro n
  change Nat.rec 0 (fun i v => bif decide (p i ∈ K) then v else v+1) n = trivia K p n
  induction n with
  | zero => simp [trivia]
  | succ n ih =>
    simp only [Nat.rec_add_one,ih,trivia,Finset.range_add_one,Finset.filter_insert]
    by_cases k : p n ∈ K <;> simp [k]

def Respects (G : Rule) (g : ℕ → ℕ) (K W : Set ℕ) := ∀ A : Presenter, ∀ T ∈ ({K,W} : Set (Set ℕ)),
  Set.range (obs A G) ⊆ T → ∀ n,trivia T (gen A G) n ≤ g n

def LargerCoverage (G : Rule) (K W : Set ℕ) (r : ℝ) := ∀ A : Presenter,
  Set.range (obs A G)=K → Coverage (Set.range (gen A G)) W r

theorem sweeper_respects {K W : Set ℕ} (hi : K.Infinite) (hj : (W\K).Infinite) (sub : K⊆W)
    {g b : ℕ → ℕ} (mono : Monotone b) (bd : ∀ n,b n ≤ g n) :
    Respects (sweeper K (W\K) hi hj b) g K W := by
  classical
  let G := sweeper K (W\K) hi hj b
  intro A T mem _ n
  have supports : K ⊆ T := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl|rfl
    · exact fun _ h => h
    · exact sub
  have inc : ((range n).filter (fun i => gen A G i ∉ T)) ⊆ exceptionalRounds b n := by
    intro i hx
    obtain ⟨lt,bad⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨lt,fun ok => bad (supports ?_)⟩
    change (if ordinary b (play A G i).length then _ else _) ∈ K
    rw [play_length,if_pos ok]
    exact (pick_spec ..).1
  exact (Finset.card_le_card inc).trans ((number_extra b n) ▸ ((count_bounds mono n).1.trans (bd n)))

theorem bounded_leak {K W : Set ℕ} {p : ℕ → ℕ} {C : ℕ} (bd : ∀ t,trivia K p t≤C) (n : ℕ) :
    mass (Set.range p ∩ (W\K)) n ≤ C := by
  classical
  let T := segment (Set.range p ∩ (W\K)) n
  let first (x : ℕ) := if h : ∃ i,p i=x then Nat.find h else 0
  let t := T.sup first+1
  have inc : T ⊆ ((range t).filter (fun i => p i∉K)).image p := by
    intro x hx
    obtain ⟨i,hi⟩ := (in_segment.mp hx).2.1
    have ex : ∃ i,p i=x := ⟨i,hi⟩
    have eq : p (first x)=x := by simp only [first,dif_pos ex]; exact Nat.find_spec ex
    exact mem_image.mpr ⟨first x,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hx)),
      by rw [eq]; exact (in_segment.mp hx).2.2.2⟩,eq⟩
  have le := (Finset.card_le_card inc).trans (Finset.card_image_le.trans (bd t))
  unfold mass
  exact_mod_cast le

theorem race_obstruction {K W : Set ℕ} (hi : K.Infinite) (sub : K⊆W) {a r : ℝ}
    (den : ExactDensity K W a) (greater : a/2<r) (G : Rule) (fresh : Fresh G)
    (good : Coverage (Set.range (gen (racer K hi) G)) W r) :
    Unbounded (trivia K (gen (racer K hi) G)) := by
  classical
  let A := racer K hi
  let P := Set.range (gen A G)
  by_contra no
  unfold Unbounded at no
  push Not at no
  obtain ⟨C,hC⟩ := no
  let ε := (r-a/2)/4
  have pos : 0<ε := by dsimp [ε]; linarith
  have cover := good ε pos
  have small := negligible hi sub (2*C) ε pos
  obtain ⟨N,all⟩ := ((cover.join (den ε pos)).join (small.join (count_grows (hi.mono sub) 1)))
  obtain ⟨⟨ok,hd⟩,err,w⟩ := all N le_rfl
  have beyond := bounded_leak (W:=W) (fun t => (hC t).le) N
  have eq := part_mass K W P sub N
  have rcap := race_cap hi G fresh N
  change 2*((segment K N).filter (·∈Set.range (gen A G))).card ≤ (segment K N).card + errorTerm (segment K N).card at rcap
  rw [←sub_mass] at rcap
  have cap : 2*mass (P∩K) N ≤ mass K N + (errorTerm (segment K N).card : ℝ) := by unfold mass; exact_mod_cast rcap
  have positive : 0 < mass W N := by unfold mass; exact_mod_cast w
  change (r-ε)*mass W N ≤ mass (P∩W) N at ok
  change mass (P∩(W\K)) N ≤ C at beyond
  push_cast at err
  dsimp [ε] at ok hd err
  nlinarith [hd.2,mul_pos (sub_pos.mpr greater) positive]

theorem sharp_race_cap {K W : Set ℕ} (hi : K.Infinite) (sub : K⊆W) {a r : ℝ}
    (den : ExactDensity K W a) (greater : 1-a/2<r) (G : Rule) (fresh : Fresh G) :
    ¬ Coverage (Set.range (gen (racer K hi) G)) W r := by
  classical
  intro good
  let A := racer K hi
  let P := Set.range (gen A G)
  let ε := (r-(1-a/2))/4
  have pos : 0<ε := by dsimp [ε]; linarith
  obtain ⟨n,all⟩ := (((good ε pos).join (den ε pos)).join ((negligible hi sub 0 ε pos).join (count_grows (hi.mono sub) 1)))
  obtain ⟨⟨ok,hd⟩,err,w⟩ := all n le_rfl
  have separate := part_mass K W P sub n
  have total := whole_mass K W sub n
  have comp : mass (P∩(W\K)) n ≤ mass (W\K) n := by
    unfold mass
    exact_mod_cast Finset.card_le_card (show segment (P∩(W\K)) n ⊆ segment (W\K) n from
      fun x hx => in_segment.mpr ⟨(in_segment.mp hx).1,(in_segment.mp hx).2.2⟩)
  have rcap := race_cap hi G fresh n
  change 2*((segment K n).filter (·∈Set.range (gen A G))).card ≤ (segment K n).card + errorTerm (segment K n).card at rcap
  rw [←sub_mass] at rcap
  have cap : 2*mass (P∩K) n ≤ mass K n + (errorTerm (segment K n).card : ℝ) := by unfold mass; exact_mod_cast rcap
  have positive : 0 < mass W n := by unfold mass; exact_mod_cast w
  change (r-ε)*mass W n ≤ mass (P∩W) n at ok
  push_cast at err
  dsimp [ε] at ok hd err
  nlinarith [hd.1,mul_pos (sub_pos.mpr greater) positive]

/-- An effective minorant is equivalent to beating half the smaller target's
relative density, and also to attaining the sharp high-coverage branch. -/
theorem effective_dichotomy {K W : Set ℕ} (sub : K⊆W) (hi : K.Infinite) (hj : (W\K).Infinite)
    (hk : ComputablePred (·∈K)) (hw : ComputablePred (·∈W))
    {a : ℝ} (pos : 0<a) (lt : a<1) (den : ExactDensity K W a) (g : ℕ → ℕ) :
    (Minorant g ↔ ∃ G : Rule, Computable₂ G ∧ Fresh G ∧ Respects G g K W ∧ LargerCoverage G K W (1-a/2)) ∧
    (Minorant g ↔ ∃ G : Rule, Computable₂ G ∧ Fresh G ∧ Respects G g K W ∧ ∀ A : Presenter, Set.range (obs A G)=K → ∃ r > a/2, Coverage (Set.range (gen A G)) W r) := by
  classical
  have hc : ComputablePred (·∈W\K) := by
    refine ⟨inferInstance,?_⟩
    exact (Primrec.and.to_comp.to₂.comp hw.decide (Primrec.not.to_comp.comp hk.decide)).of_eq fun _ => by simp [Set.mem_diff]
  have forward : Minorant g → ∃ G : Rule, Computable₂ G ∧ Fresh G ∧ Respects G g K W ∧ LargerCoverage G K W (1-a/2) := by
    rintro ⟨b,eff,mono,un,bd⟩
    exact ⟨_,sweep_comp hi hj hk hc eff,sweep_fresh K (W\K) hi hj b,sweeper_respects hi hj sub mono bd,
      fun A h => high_coverage hi hj sub mono un den A h.subset⟩
  have back (G : Rule) (h : Computable₂ G) (fr : Fresh G) (ok : Respects G g K W)
      (r : ℝ) (greater : a/2<r) (good : Coverage (Set.range (gen (racer K hi) G)) W r) : Minorant g := by
    let A := racer K hi
    have ca := racer_comp hi hk
    have cp := play_comp ca h
    have elem : Computable (gen A G) := h.comp cp (ca.comp cp)
    exact ⟨_,trivia_comp hk elem,trivia_mono ..,race_obstruction hi sub den greater G fr good,
      ok A K (by simp) (race_exhausts hi G).subset⟩
  have strict : a/2 < 1-a/2 := by linarith
  refine ⟨⟨forward,fun ⟨G,h,fr,ok,good⟩ => back G h fr ok _ strict (good _ (race_exhausts hi G))⟩,⟨?_,?_⟩⟩
  · intro min
    obtain ⟨G,h,fr,ok,good⟩ := forward min
    exact ⟨G,h,fr,ok,fun A eq => ⟨_,strict,good A eq⟩⟩
  · rintro ⟨G,h,fr,ok,always⟩
    obtain ⟨r,hr,good⟩ := always _ (race_exhausts hi G)
    exact back G h fr ok r hr good

end EffectiveTrivia

end
