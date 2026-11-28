module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Tauto
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

@[expose] public section

section

namespace SeriesParallelWitness

/-- A weakly increasing palette on the k attached vertices followed by the
original core vertex in position k. -/
abbrev Arm (k : ℕ) (C : Type*) [LinearOrder C] := {f : Fin (k+1) → C // Monotone f}

def tip {k : ℕ} {C : Type*} [LinearOrder C] (x : Arm k C) : C := x.val (Fin.last k)

def inventory {k : ℕ} {C : Type*} [LinearOrder C] (x : Arm k C) : Multiset C :=
  (List.ofFn x.val : List C)

structure Painting (k : ℕ) (C : Type*) [LinearOrder C] where
  x : Arm k C
  y : Arm k C
  z : Arm k C

variable {k : ℕ} {C : Type*} [LinearOrder C]

def Top (p : Painting k C) : Prop := tip p.x < tip p.z ∧ tip p.y ≤ tip p.z
def Bottom (p : Painting k C) : Prop := tip p.x < tip p.y ∧ tip p.x ≤ tip p.z

def monomial (p : Painting k C) : Multiset C := inventory p.x + inventory p.y + inventory p.z

def forward (p : {p : Painting k C // Top p}) : {p : Painting k C // Bottom p} := by
  obtain ⟨⟨x,y,z⟩,h⟩ := p
  by_cases xy : tip x ≤ tip y
  · exact ⟨⟨x,z,y⟩,h.1,xy⟩
  · exact ⟨⟨y,x,z⟩,lt_of_not_ge xy,h.2⟩

def backward (p : {p : Painting k C // Bottom p}) : {p : Painting k C // Top p} := by
  obtain ⟨⟨x,y,z⟩,h⟩ := p
  by_cases zy : tip z ≤ tip y
  · exact ⟨⟨x,z,y⟩,h.1,zy⟩
  · exact ⟨⟨y,x,z⟩,lt_of_not_ge zy,h.2⟩

/-- Exchange whole arms, carrying all their private chain colors with them. -/
def paintingEquiv (k : ℕ) (C : Type*) [LinearOrder C] :
    {p : Painting k C // Top p} ≃ {p : Painting k C // Bottom p} where
  toFun := forward
  invFun := backward
  left_inv := by
    rintro ⟨⟨x,y,z⟩,a,b⟩
    change tip x < tip z at a
    change tip y ≤ tip z at b
    by_cases h : tip x ≤ tip y <;> simp [forward,backward,h,a.not_ge,b]
  right_inv := by
    rintro ⟨⟨x,y,z⟩,a,b⟩
    change tip x < tip y at a
    change tip x ≤ tip z at b
    by_cases h : tip z ≤ tip y <;> simp [forward,backward,h,a.not_ge,b]

theorem equiweighted (p : {p : Painting k C // Top p}) :
    monomial ((paintingEquiv k C p).val) = monomial p.val := by
  obtain ⟨⟨x,y,z⟩,h⟩ := p
  by_cases e : tip x ≤ tip y <;> simp [paintingEquiv,forward,monomial,e,add_assoc,add_comm,add_left_comm]

/-- A weight-preserving equivalence on every monomial fiber gives equality
of every coefficient of the labeled partition enumerators. -/
def coefficientEquiv (k : ℕ) (C : Type*) [LinearOrder C] (w : Multiset C) :
    {p : {p : Painting k C // Top p} // monomial p.val = w} ≃
    {p : {p : Painting k C // Bottom p} // monomial p.val = w} :=
  (paintingEquiv k C).subtypeEquiv fun p => by rw [equiweighted]

end SeriesParallelWitness

end

section

namespace SeriesParallelWitness

/-- Finite series-parallel orders are formed by parallel or ordinal sums.
A finite chain is already an iterated ordinal sum of singletons. -/
inductive SP {V : Type*} (R : V → V → Prop) : Set V → Prop where
  | chain {A} (h : ∀ x ∈ A, ∀ y ∈ A, R x y ∨ R y x) : SP R A
  | parallel {A B} (a : SP R A) (b : SP R B) (sep : ∀ x ∈ A, x ∉ B)
      (h : ∀ x ∈ A, ∀ y ∈ B, ¬R x y ∧ ¬R y x) : SP R (A ∪ B)
  | series {A B} (a : SP R A) (b : SP R B) (sep : ∀ x ∈ A, x ∉ B)
      (h : ∀ x ∈ A, ∀ y ∈ B, R x y) : SP R (A ∪ B)

def NFree {V : Type*} (R : V → V → Prop) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    R a b → R c b → R c d → (¬R a c ∧ ¬R c a) → (¬R a d ∧ ¬R d a) →
      (¬R b d ∧ ¬R d b) → False

theorem sp_nfree {V : Type*} {R : V → V → Prop} {S : Set V} (sp : SP R S) : NFree R S := by
  induction sp with
  | chain h =>
    intro a ha b hb c hc d hd _ _ _ ac _ _
    rcases h a ha c hc with e|e
    · exact ac.1 e
    · exact ac.2 e
  | @parallel A B _ _ sep no ia ib =>
    intro a ha b hb c hc d hd ab cb cd ac ad bd
    have eqSide {x y : V} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (r : R x y) : x ∈ A ↔ y ∈ A :=
      ⟨fun h => hy.elim id (fun b => False.elim ((no _ h _ b).1 r)),
       fun h => hx.elim id (fun b => False.elim ((no _ h _ b).2 r))⟩
    have ab' := eqSide ha hb ab
    have cb' := eqSide hc hb cb
    have cd' := eqSide hc hd cd
    by_cases h : a ∈ A
    · exact ia _ h _ (ab'.mp h) _ (cb'.mpr (ab'.mp h)) _ (cd'.mp (cb'.mpr (ab'.mp h))) ab cb cd ac ad bd
    · exact ib _ (ha.resolve_left h) _ (hb.resolve_left (h ∘ ab'.mpr)) _
        (hc.resolve_left (h ∘ ab'.mpr ∘ cb'.mp)) _ (hd.resolve_left (h ∘ ab'.mpr ∘ cb'.mp ∘ cd'.mpr))
        ab cb cd ac ad bd
  | @series A B _ _ sep yes ia ib =>
    intro a ha b hb c hc d hd ab cb cd ac ad bd
    have eqSide {x y : V} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (r : ¬R x y ∧ ¬R y x) : x ∈ A ↔ y ∈ A :=
      ⟨fun h => hy.elim id (fun b => False.elim (r.1 (yes _ h _ b))),
       fun h => hx.elim id (fun b => False.elim (r.2 (yes _ h _ b)))⟩
    have ac' := eqSide ha hc ac
    have ad' := eqSide ha hd ad
    have bd' := eqSide hb hd bd
    by_cases h : a ∈ A
    · exact ia _ h _ (bd'.mpr (ad'.mp h)) _ (ac'.mp h) _ (ad'.mp h) ab cb cd ac ad bd
    · exact ib _ (ha.resolve_left h) _ (hb.resolve_left (h ∘ ad'.mpr ∘ bd'.mp)) _
        (hc.resolve_left (h ∘ ac'.mpr)) _ (hd.resolve_left (h ∘ ad'.mpr)) ab cb cd ac ad bd

end SeriesParallelWitness

end

section

namespace SeriesParallelWitness

abbrev Site (k : ℕ) := Fin 3 × Fin (k+1)

/-- The final arm position is the core vertex itself. A cross-arm relation
ends at the upper core vertex, with all positions in the lower arm below it. -/
def relation {k : ℕ} (top : Bool) (v w : Site k) : Prop :=
  (v.1 = w.1 ∧ v.2 ≤ w.2) ∨ (w.2 = Fin.last k ∧
    if top then v.1 < 2 ∧ w.1 = 2 else v.1 = 0 ∧ w.1 ≠ 0)

theorem order_laws (k : ℕ) (top : Bool) : IsPartialOrder (Site k) (relation top) where
  refl _ := Or.inl ⟨rfl,le_rfl⟩
  trans := by
    rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,l⟩
    cases top <;> simp only [relation,Bool.false_eq_true,ite_true,ite_false]
    all_goals have bnd := j.isLt; have bnd' := l.isLt
    all_goals intro h h'; rcases h with ⟨eq,le⟩|⟨rfl,ac⟩ <;> rcases h' with ⟨eq',le'⟩|⟨rfl,bc⟩
    all_goals first | exact Or.inl ⟨eq.trans eq',le.trans le'⟩ | (right; constructor <;> first | rfl | omega | (apply Fin.ext; simp; omega) | simp_all)
  antisymm := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    cases top <;> simp only [relation,Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq]
    all_goals intro h h'; rcases h with ⟨eq,le⟩|⟨_,ac⟩ <;> rcases h' with ⟨eq',le'⟩|⟨_,bc⟩
    all_goals first | exact ⟨eq,le_antisymm le le'⟩ | (exfalso; simp_all)
    all_goals omega

theorem upper_series (k : ℕ) : SP (relation (k := k) true) Set.univ := by
  let X : Set (Site k) := {v | v.1 = 0}
  let Y : Set (Site k) := {v | v.1 = 1}
  let Z : Set (Site k) := {v | v.1 = 2 ∧ v.2 ≠ Fin.last k}
  let T : Set (Site k) := {v | v.1 = 2 ∧ v.2 = Fin.last k}
  have fiber (A : Set (Site k)) (j : Fin 3) (fixed : ∀ x ∈ A, x.1 = j) : SP (relation true) A := by
    refine SP.chain fun x hx y hy => ?_
    have e := (fixed x hx).trans (fixed y hy).symm
    rcases le_total x.2 y.2 with h|h
    · exact Or.inl (Or.inl ⟨e,h⟩)
    · exact Or.inr (Or.inl ⟨e.symm,h⟩)
  have sx := fiber X 0 (fun _ h => h)
  have sy := fiber Y 1 (fun _ h => h)
  have sz := fiber Z 2 (fun _ h => h.1)
  have st := fiber T 2 (fun _ h => h.1)
  have xy := SP.parallel sx sy (by rintro x (hx : x.1 = 0) (hy : x.1 = 1); omega)
    (by intro x hx y hy; change x.1 = 0 at hx; change y.1 = 1 at hy; simp [relation,hx,hy])
  have xyz := SP.parallel xy sz (by
    intro x hx hz
    change x.1 = 0 ∨ x.1 = 1 at hx
    have := hz.1; omega) (by
    intro x hx y hy
    change x.1 = 0 ∨ x.1 = 1 at hx
    rcases hy with ⟨hy,ht⟩
    rcases hx with hx|hx <;> simp [relation,hx,hy,ht])
  have all := SP.series xyz st (by
    intro x hx hz
    change (x.1 = 0 ∨ x.1 = 1) ∨ x.1 = 2 ∧ x.2 ≠ Fin.last k at hx
    have := hz.1; have := hz.2; omega) (by
    intro x hx y hy
    change (x.1 = 0 ∨ x.1 = 1) ∨ x.1 = 2 ∧ x.2 ≠ Fin.last k at hx
    rcases hy with ⟨hy,ht⟩
    rcases hx with (hx|hx)|⟨hx,_⟩
    · exact Or.inr ⟨ht,by simp [hx,hy]⟩
    · exact Or.inr ⟨ht,by simp [hx,hy]⟩
    · exact Or.inl ⟨hx.trans hy.symm,ht ▸ Fin.le_last _⟩)
  convert all using 1
  ext x
  change True ↔ ((x.1 = 0 ∨ x.1 = 1) ∨ x.1 = 2 ∧ x.2 ≠ Fin.last k) ∨ x.1 = 2 ∧ x.2 = Fin.last k
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 x.1 with h | h | h <;> by_cases e : x.2 = Fin.last k <;> tauto

theorem lower_not_series (k : ℕ) : ¬SP (relation (k := k+1) false) Set.univ := by
  intro sp
  let a : Site (k+1) := (1,0)
  let b : Site (k+1) := (1,Fin.last _)
  let c : Site (k+1) := (0,Fin.last _)
  let d : Site (k+1) := (2,Fin.last _)
  have neq : (0 : Fin (k+1+1)) ≠ Fin.last (k+1) := by intro h; have := congrArg Fin.val h; simp at this
  apply sp_nfree sp a trivial b trivial c trivial d trivial
  all_goals simp [a,b,c,d,relation,neq,Ne.symm neq]

end SeriesParallelWitness

end

section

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

end

section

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

end
