module

public import SolvedProblems.SeriesParallelPartitions

@[expose] public section

namespace SeriesParallelWitness

/-- Concrete injective vertex labels, increasing on private chains.
In the upper-core tree the arm order is 1,2,0. In the lower-core
tree the order is 1,0,2. -/
def rank (top : Bool) (i : Fin 3) : ℕ :=
  if i.val = 0 then (if top then 2 else 1) else if i.val = 1 then 0 else (if top then 1 else 2)

def label {k : ℕ} (top : Bool) (x : Site k) := rank top x.1 * (k+1) + x.2.val

theorem label_injective (k : ℕ) (top : Bool) : Function.Injective (label (k := k) top) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  have ha := a.isLt
  have hb := b.isLt
  cases top <;> fin_cases i <;> fin_cases j <;> simp [label,rank,Fin.ext_iff] <;> omega

def Respects {k : ℕ} {C : Type*} [LinearOrder C] (top : Bool) (f : Site k → C) : Prop :=
  ∀ x y, relation top x y → f x ≤ f y ∧ (label top y < label top x → f x < f y)

theorem strict_from_label {k : ℕ} {C : Type*} [LinearOrder C] (top : Bool) (f : Partitions top k C) :
    Respects top f.val := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  refine ⟨f.property.1 _ _ e,fun descent => ?_⟩
  have ha := a.isLt
  have hb := b.isLt
  rcases e with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · change rank top i * (k+1) + b.val < rank top i * (k+1) + a.val at descent
    exact False.elim (Nat.not_lt_of_ge h (Nat.lt_of_add_lt_add_left descent))
  · have weak := f.property.1 (i,a) (i,Fin.last _) (Or.inl ⟨rfl,Fin.le_last _⟩)
    have strict := f.property.2
    cases top <;> fin_cases i <;> fin_cases j <;>
      simp_all [label,rank] <;> first | exact weak.trans_lt strict | omega

theorem partition_of_respects {k : ℕ} {C : Type*} [LinearOrder C] (top : Bool) (f : Site k → C)
    (h : Respects top f) : (∀ x y, relation top x y → f x ≤ f y) ∧
    (if top then f (0,Fin.last k) < f (2,Fin.last k) else f (0,Fin.last k) < f (1,Fin.last k)) := by
  refine ⟨fun x y e => (h x y e).1,?_⟩
  cases top
  · apply (h _ _ (Or.inr ⟨rfl,by simp⟩)).2
    simp [label,rank]
  · apply (h _ _ (Or.inr ⟨rfl,by simp⟩)).2
    simp [label,rank]

noncomputable def labeledCoefficient (top : Bool) (k m : ℕ) (w : Multiset (Fin m)) :=
  Nat.card {f : Site k → Fin m // Respects top f ∧ content k f = w}

theorem coefficient_eq (top : Bool) (k m : ℕ) (w : Multiset (Fin m)) :
    labeledCoefficient top k m w = coefficient top k m w := by
  apply Nat.card_congr
  exact ⟨fun f => ⟨⟨f.val,partition_of_respects top _ f.property.1⟩,f.property.2⟩,
    fun f => ⟨f.val.val,strict_from_label top f.val,f.property⟩,fun _ => rfl,fun _ => rfl⟩

/-- The labeled P-partition coefficient tests the conventional weak
order and strict label descents for every comparable pair of vertices. -/
theorem labeled_separation (k : ℕ) :
    SP (relation (k := k+1) true) Set.univ ∧ ¬SP (relation (k := k+1) false) Set.univ ∧
      Fintype.card (Site (k+1)) = 3*(k+2) ∧
      ∀ m (w : Multiset (Fin m)), labeledCoefficient true (k+1) m w = labeledCoefficient false (k+1) m w := by
  obtain ⟨positive,negative,n,equal⟩ := separation k
  exact ⟨positive,negative,n,fun m w => (coefficient_eq ..).trans ((equal m w).trans (coefficient_eq ..).symm)⟩

end SeriesParallelWitness
