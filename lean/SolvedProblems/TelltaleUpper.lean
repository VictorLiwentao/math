module

public import SolvedProblems.RobustTelltales

@[expose] public section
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
