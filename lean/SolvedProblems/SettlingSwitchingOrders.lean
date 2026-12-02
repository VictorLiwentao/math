module

public import SolvedProblems.SettlingUniversalEmbedding
public import SolvedProblems.SettlingCapacity

@[expose] public section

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
