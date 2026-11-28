module

public import SolvedProblems.SeriesParallelTrees
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SeriesParallelWitness

variable {k : ℕ} {C : Type*} [LinearOrder C]

def Painting.atSite (p : Painting k C) (v : Site k) : C :=
  if v.1 = 0 then p.x.val v.2 else if v.1 = 1 then p.y.val v.2 else p.z.val v.2

/-- Weak throughout the order and strict on the single marked core cover. -/
def Partitions (top : Bool) (k : ℕ) (C : Type*) [LinearOrder C] :=
  {f : Site k → C // (∀ x y, relation top x y → f x ≤ f y) ∧
    (if top then f (0,Fin.last k) < f (2,Fin.last k) else f (0,Fin.last k) < f (1,Fin.last k))}

def toPartition (top : Bool) (p : Painting k C) (h : if top then Top p else Bottom p) :
    Partitions top k C := by
  refine ⟨p.atSite,fun x y rel => ?_,?_⟩
  · rcases x with ⟨i,a⟩
    rcases y with ⟨j,b⟩
    rcases rel with ⟨rfl,ab⟩|⟨rfl,ij⟩
    · unfold Painting.atSite
      dsimp
      split <;> first | exact p.x.property ab | (split <;> first | exact p.y.property ab | exact p.z.property ab)
    · have hx := p.x.property (Fin.le_last a)
      have hy := p.y.property (Fin.le_last a)
      cases top
      · change Bottom p at h
        change i = 0 ∧ j ≠ 0 at ij
        obtain ⟨rfl,nj⟩ := ij
        fin_cases j <;> simp_all [Painting.atSite,Bottom,tip] <;> first | exact hx.trans h.1.le | exact hx.trans h.2
      · change Top p at h
        change i < 2 ∧ j = 2 at ij
        obtain ⟨hi,rfl⟩ := ij
        fin_cases i <;> simp_all [Painting.atSite,Top,tip] <;> first | exact hx.trans h.1.le | exact hy.trans h.2
  · cases top <;> simpa [Painting.atSite,tip] using h.1

def fromPartition (top : Bool) (f : Partitions top k C) : Painting k C :=
  let arm (i : Fin 3) : Arm k C := ⟨fun a => f.val (i,a),fun _ _ h => f.property.1 _ _ (Or.inl ⟨rfl,h⟩)⟩
  ⟨arm 0,arm 1,arm 2⟩

theorem from_valid (top : Bool) (f : Partitions top k C) :
    if top then Top (fromPartition top f) else Bottom (fromPartition top f) := by
  cases top
  · exact ⟨f.property.2,f.property.1 _ _ (Or.inr ⟨rfl,by dsimp; decide⟩)⟩
  · exact ⟨f.property.2,f.property.1 _ _ (Or.inr ⟨rfl,by dsimp; decide⟩)⟩

def partitionEquiv (top : Bool) (k : ℕ) (C : Type*) [LinearOrder C] :
    {p : Painting k C // if top then Top p else Bottom p} ≃ Partitions top k C where
  toFun p := toPartition top p.val p.property
  invFun f := ⟨fromPartition top f,from_valid top f⟩
  left_inv := by
    rintro ⟨⟨x,y,z⟩,h⟩
    apply Subtype.ext
    simp [fromPartition,toPartition,Painting.atSite]
  right_inv := by
    intro f
    apply Subtype.ext
    funext ⟨i,a⟩
    fin_cases i <;> simp [toPartition,fromPartition,Painting.atSite]

/-- Counts all color occurrences, once per actual vertex of the Hasse tree. -/
def content (k : ℕ) (f : Site k → C) : Multiset C :=
  (List.ofFn (fun i => f ((Fin.last 0).castSucc.castSucc,i)) : Multiset C) +
    (List.ofFn (fun i => f ((Fin.last 1).castSucc,i)) : Multiset C) +
    (List.ofFn (fun i => f (Fin.last 2,i)) : Multiset C)

theorem content_to (top : Bool) (p : {p : Painting k C // if top then Top p else Bottom p}) :
    content k ((partitionEquiv top k C p).val) = monomial p.val := by
  change content k p.val.atSite = _
  have ex : (fun i => p.val.atSite ((Fin.last 0).castSucc.castSucc,i)) = p.val.x.val := rfl
  have ey : (fun i => p.val.atSite ((Fin.last 1).castSucc,i)) = p.val.y.val := rfl
  have ez : (fun i => p.val.atSite (Fin.last 2,i)) = p.val.z.val := rfl
  simp only [content,ex,ey,ez,monomial,inventory]

noncomputable def coefficient (top : Bool) (k m : ℕ) (w : Multiset (Fin m)) : ℕ :=
  Nat.card {f : Partitions top k (Fin m) // content k f.val = w}

theorem equal_coefficients (k m : ℕ) (w : Multiset (Fin m)) :
    coefficient true k m w = coefficient false k m w := by
  let top := (partitionEquiv true k (Fin m)).subtypeEquiv (p := fun p => monomial p.val = w)
      (q := fun f => content k f.val = w) (fun p => by rw [content_to])
  let bot := (partitionEquiv false k (Fin m)).subtypeEquiv (p := fun p => monomial p.val = w)
      (q := fun f => content k f.val = w) (fun p => by rw [content_to])
  exact Nat.card_congr (top.symm.trans ((coefficientEquiv k (Fin m) w).trans bot))

/-- All coefficients agree on every finite palette, while the two underlying
orders have opposite series-parallel status for each positive graft length. -/
theorem separation (k : ℕ) :
    SP (relation (k := k+1) true) Set.univ ∧ ¬ SP (relation (k := k+1) false) Set.univ ∧
      Fintype.card (Site (k+1)) = 3*(k+2) ∧
      ∀ m (w : Multiset (Fin m)), coefficient true (k+1) m w = coefficient false (k+1) m w :=
  ⟨upper_series _,lower_not_series _,by simp [Site],equal_coefficients _⟩

end SeriesParallelWitness
