module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.IntervalCases

@[expose] public section

section

namespace TreeColourFaces

/-- Numbered trees grown by adding one new vertex adjacent to one old vertex.
This construction includes every finite nonempty tree. -/
inductive Tree : ℕ → Type where
  | root : Tree 1
  | attach {n : ℕ} (before : Tree n) (parent : Fin n) : Tree (n+1)

open Tree

/-- Lists of allowable colorings together with their actual palette at each
vertex. The injection gives an ordering to a two-color palette. -/
structure Space (n k : ℕ) (sizes : ℕ → ℕ) where
  carrier : Type
  finite : Fintype carrier
  colors : carrier → (v : Fin n) → Fin (sizes v.val) ↪ Fin k

attribute [instance] Space.finite

def allowed {s k : ℕ} (old : Fin s ↪ Fin k) : Finset (Fin k) := (Finset.univ.map old)ᶜ

theorem card_allowed {s k : ℕ} (old : Fin s ↪ Fin k) : (allowed old).card = k-s := by
  simp [allowed,Finset.card_compl]

/-- Grow the entire space of compatible choices on a tree. Each new palette
is an injection into the complement of the colors at its unique parent.
Distinct choices at a doubled vertex distinguish the two orders of its colors. -/
noncomputable def space (k : ℕ) (s : ℕ → ℕ) : {n : ℕ} → Tree n → Space n k s
  | _, .root => {
      carrier := Fin (s 0) ↪ Fin k
      finite := inferInstance
      colors := fun c v => Fin.cases c (fun v => Fin.elim0 v) v }
  | _, @Tree.attach n t p =>
    let old := space k s t
    let A (c : old.carrier) := ↥(allowed (old.colors c p))
    { carrier := (c : old.carrier) × (Fin (s n) ↪ A c)
      finite := inferInstance
      colors := fun c => Fin.lastCases
        (c.2.trans (Function.Embedding.subtype _))
        (fun i => old.colors c.1 i) }

/-- Cardinal computed by successively choosing the palette at each vertex. -/
def assignments (k : ℕ) (s : ℕ → ℕ) : {n : ℕ} → Tree n → ℕ
  | _, .root => k.descFactorial (s 0)
  | _, @Tree.attach n t p => assignments k s t * (k-s p.val).descFactorial (s n)

theorem card_space (k : ℕ) (s : ℕ → ℕ) {n} (t : Tree n) :
    Fintype.card (space k s t).carrier = assignments k s t := by
  induction t with
  | root => change Fintype.card (Fin (s 0) ↪ Fin k) = _; simp [assignments]
  | @attach n t p ih =>
    change Fintype.card ((c : (space k s t).carrier) ×
      (Fin (s n) ↪ ↥(allowed ((space k s t).colors c p)))) = _
    simp only [Fintype.card_sigma,Fintype.card_embedding_eq,Fintype.card_fin,
      Fintype.card_coe,card_allowed,Finset.sum_const,Finset.card_univ]
    rw [ih]
    rfl

/-- A square has two changing coordinates, and all other vertices carry a
single color. Its four proper colorings are the four choices of corners. -/
def sizes (i j : ℕ) (v : ℕ) := if v=i ∨ v=j then 2 else 1

def pairs (n : ℕ) := (List.range n).flatMap fun i => ((List.range i).map fun j => (j,i))

/-- Each square contributes four ordered palette choices, from the two orders
of each of the two changing colors. -/
noncomputable def orderedFaces (k : ℕ) {n} (t : Tree n) :=
  ((pairs n).map fun ij => Fintype.card (space k (sizes ij.1 ij.2) t).carrier).sum

theorem ordered_faces_eq (k : ℕ) {n} (t : Tree n) :
    orderedFaces k t = ((pairs n).map fun ij => assignments k (sizes ij.1 ij.2) t).sum := by
  simp only [orderedFaces,card_space]

end TreeColourFaces

end

section

namespace TreeColourFaces

/-- Compatibility of actual palettes on each edge, in vertex-number order. -/
def Compatible {k : ℕ} (s : ℕ → ℕ) :
    {n : ℕ} → Tree n → ((v : Fin n) → Fin (s v.val) ↪ Fin k) → Prop
  | _, .root, _ => True
  | _, @Tree.attach n t p, f =>
    Compatible s t (fun v => f v.castSucc) ∧
    ∀ a b, f (Fin.last n) a ≠ f p.castSucc b

theorem mem_allowed {s k} (p : Fin s ↪ Fin k) (v : Fin k) :
    v ∈ allowed p ↔ ∀ i, v ≠ p i := by
  simp [allowed,Finset.mem_map,eq_comm]

theorem colors_compatible {k} (s : ℕ → ℕ) {n} (t : Tree n) (c : (space k s t).carrier) :
    Compatible s t ((space k s t).colors c) := by
  induction t with
  | root => trivial
  | @attach n t p ih =>
    rcases c with ⟨c,u⟩
    constructor
    · simpa [space,Fin.lastCases_castSucc] using ih c
    · intro a b
      simpa [space] using (mem_allowed _ _).mp (u a).property b

theorem colors_unique {k} (s : ℕ → ℕ) {n} (t : Tree n) :
    Function.Injective (space k s t).colors := by
  induction t with
  | root =>
    intro c d h
    exact congrFun h 0
  | @attach n t p ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ h
    have ec : c=d := ih (funext fun i => by
      simpa [space] using congrFun h i.castSucc)
    subst d
    have ev : u = v := by
      apply DFunLike.ext
      intro a
      apply Subtype.ext
      simpa [space] using congrArg (fun (g : Fin (s n) ↪ Fin k) => g a) (congrFun h (Fin.last n))
    subst v
    rfl

theorem colors_complete {k} (s : ℕ → ℕ) {n} (t : Tree n)
    (a : (v : Fin n) → Fin (s v.val) ↪ Fin k) (h : Compatible s t a) :
    ∃ c : (space k s t).carrier, (space k s t).colors c = a := by
  induction t with
  | root =>
    refine ⟨a 0, funext ?_⟩
    intro v
    obtain rfl : v=0 := Subsingleton.elim _ _
    rfl
  | @attach n t p ih =>
    obtain ⟨c,hc⟩ := ih (fun i => a i.castSucc) h.1
    let u : Fin (s n) ↪ ↥(allowed ((space k s t).colors c p)) :=
      { toFun i := ⟨a (Fin.last n) i, (mem_allowed _ _).mpr (fun b => by
          rw [hc]; exact h.2 i b)⟩
        inj' := fun x y eq => (a _).injective (congrArg Subtype.val eq) }
    refine ⟨⟨c,u⟩, funext ?_⟩
    apply Fin.lastCases
    · simp only [space,Fin.lastCases_last]
      apply DFunLike.ext
      intro i
      rfl
    · intro i
      simpa [space] using congrFun hc i

/-- The other two corners in an induced square in a Hamming graph must be
the two combinations of its changing coordinates. This applies in every
induced subgraph, in particular to the proper colorings of a finite graph. -/
def ChangesOnly {V C : Type*} (a b : V → C) (i : V) :=
  a i ≠ b i ∧ ∀ v, v ≠ i → a v = b v

theorem square_coordinates {V C : Type*} (a b c d : V → C) (i j u v : V)
    (ab : ChangesOnly a b i) (ad : ChangesOnly a d j)
    (bc : ChangesOnly b c u) (dc : ChangesOnly d c v)
    (ij : i ≠ j) (ac : a ≠ c) :
    u=j ∧ v=i ∧ c i=b i ∧ c j=d j ∧ ∀ l, l ≠ i → l ≠ j → c l = a l := by
  have bi : b i ≠ d i := by rw [← ad.2 i ij]; exact ab.1.symm
  have bj : b j ≠ d j := by rw [← ab.2 j ij.symm]; exact ad.1
  have step (l : V) (h : b l ≠ d l) : l=u ∨ l=v := by
    by_contra! e
    exact h ((bc.2 l e.1).trans (dc.2 l e.2).symm)
  rcases step i bi with h | h <;> rcases step j bj with k | k
  · exact False.elim (ij (h.trans k.symm))
  · subst u; subst v
    exfalso
    apply ac
    funext l
    by_cases e : l=i
    · subst l; exact (ad.2 i ij).trans (dc.2 i ij)
    · exact (ab.2 l e).trans (bc.2 l e)
  · subst v; subst u
    exact ⟨rfl,rfl,(bc.2 _ ij).symm,(dc.2 _ ij.symm).symm,
      fun l hi hj => ((ab.2 _ hi).trans (bc.2 _ hj)).symm⟩
  · exact False.elim (ij (h.trans k.symm))

end TreeColourFaces

end

section

namespace TreeColourFaces
open Tree

/-- Numbers of factors k, k-1, k-2, k-3 produced by a given pair of vertices. -/
structure Factors where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def Factors.value (k : ℕ) (t : Factors) : ℕ :=
  k^t.a * (k-1)^t.b * (k-2)^t.c * (k-3)^t.d

def extra (i j v : ℕ) : Bool := decide (v=i ∨ v=j)

def startFactors (marked : Bool) : Factors := ⟨1, if marked then 1 else 0, 0, 0⟩

def extendFactors (parent marked : Bool) (f : Factors) : Factors :=
  if parent then
    {f with c := f.c+1, d := f.d+(if marked then 1 else 0)}
  else
    {f with b := f.b+1, c := f.c+(if marked then 1 else 0)}

def factors (i j : ℕ) : {n : ℕ} → Tree n → Factors
  | _,.root => startFactors (extra i j 0)
  | _,@Tree.attach n t p => extendFactors (extra i j p.val) (extra i j n) (factors i j t)

theorem factor_value {n} (t : Tree n) (k i j : ℕ) :
    (factors i j t).value k = assignments k (sizes i j) t := by
  induction t with
  | root =>
    by_cases h : 0=i ∨ 0=j <;>
      simp [factors,Factors.value,assignments,startFactors,extra,sizes,h,Nat.descFactorial_succ]
    all_goals ring
  | @attach n t p ih =>
    rw [assignments,← ih]
    by_cases hp : p.val=i ∨ p.val=j <;> by_cases h : n=i ∨ n=j <;>
      simp [factors,extendFactors,Factors.value,extra,sizes,hp,h,Nat.descFactorial_succ,
        pow_succ,Nat.sub_sub] <;> ring

abbrev Histogram := List (Factors × ℕ)

def bump (v : Factors) : Histogram → Histogram
  | [] => [(v,1)]
  | (f,n) :: tail => if f=v then (f,n+1) :: tail else (f,n) :: bump v tail

def total (k : ℕ) (h : Histogram) := (h.map fun p => p.1.value k * p.2).sum

theorem total_bump (k : ℕ) (f : Factors) (h : Histogram) :
    total k (bump f h) = f.value k + total k h := by
  induction h with
  | nil => simp [bump,total]
  | cons a h ih =>
    rcases a with ⟨g,m⟩
    by_cases he : g=f
    · subst g; simp [bump,total,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    · simpa [bump,total,he,Nat.add_left_comm] using congrArg (g.value k*m + ·) ih

def addGroup {n} (t : Tree n) (j : ℕ) (h : Histogram) : Histogram :=
  (List.range j).foldl (fun a i => bump (factors i j t) a) h

def grouped {n} (t : Tree n) : ℕ → Histogram
  | 0 => []
  | j+1 => addGroup t j (grouped t j)

theorem total_fold {n} (t : Tree n) (k j : ℕ) (xs : List ℕ) (h : Histogram) :
    total k (xs.foldl (fun a i => bump (factors i j t) a) h) =
      ((xs.map fun i => (factors i j t).value k).sum) + total k h := by
  induction xs generalizing h with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons,ih,total_bump,List.map_cons,List.sum_cons]
    omega

/-- Four choices of a distinguished corner for each induced square. The
changing coordinates are in increasing order, so their order is fixed. -/
noncomputable def squareCorners {n} (t : Tree n) (k : ℕ) :=
  ((List.range n).map fun j => ((List.range j).map fun i =>
    Fintype.card (space k (sizes i j) t).carrier).sum).sum

theorem grouped_counts {n} (t : Tree n) (k l : ℕ) :
    total k (grouped t l) =
    ((List.range l).map fun j => ((List.range j).map fun i =>
      Fintype.card (space k (sizes i j) t).carrier).sum).sum := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [grouped,addGroup,total_fold,ih]
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,card_space,factor_value]
    omega

end TreeColourFaces

end

section

namespace TreeColourFaces

structure Palettes (n k : ℕ) (s : ℕ → ℕ) where
  carrier : Type
  finite : Fintype carrier
  read : carrier → (v : Fin n) → {a : Finset (Fin k) // a.card = s v.val}

attribute [instance] Palettes.finite

/-- Unordered palettes: at every leaf attachment choose any subset of the
prescribed size disjoint from the colors already present at the parent. -/
def palettes (k : ℕ) (s : ℕ → ℕ) : {n : ℕ} → Tree n → Palettes n k s
  | _, .root =>
    { carrier := ↥((Finset.univ : Finset (Fin k)).powersetCard (s 0))
      finite := inferInstance
      read := fun c => Fin.cases ⟨c.val,(Finset.mem_powersetCard.mp c.property).2⟩
                           (fun i => Fin.elim0 i) }
  | _, @Tree.attach n t p =>
    let old := palettes k s t
    { carrier := (c : old.carrier) × ↥((old.read c p).valᶜ.powersetCard (s n))
      finite := inferInstance
      read := fun c => Fin.lastCases
        ⟨c.2.val,(Finset.mem_powersetCard.mp c.2.property).2⟩
        (fun i => old.read c.1 i) }

def choices (k : ℕ) (s : ℕ → ℕ) : {n : ℕ} → Tree n → ℕ
  | _, .root => k.choose (s 0)
  | _, @Tree.attach n t p => choices k s t * (k-s p.val).choose (s n)

theorem card_palettes (k : ℕ) (s : ℕ → ℕ) {n} (t : Tree n) :
    Fintype.card (palettes k s t).carrier = choices k s t := by
  induction t with
  | root =>
    change Fintype.card ↥((Finset.univ : Finset (Fin k)).powersetCard (s 0)) = k.choose (s 0)
    rw [Fintype.card_coe,Finset.card_powersetCard]
    simp
  | @attach n t p ih =>
    change Fintype.card ((c : (palettes k s t).carrier) × ↥(((palettes k s t).read c p).valᶜ.powersetCard (s n))) = _
    have hc (c : (palettes k s t).carrier) : ((palettes k s t).read c p).val.card = s p.val :=
      ((palettes k s t).read c p).property
    simp only [Fintype.card_sigma,Fintype.card_coe,Finset.card_powersetCard,
      Finset.card_compl,Fintype.card_fin,hc,Finset.sum_const,Finset.card_univ]
    rw [ih]
    rfl

theorem multiplicity (k : ℕ) (s : ℕ → ℕ) {n} (t : Tree n) :
    assignments k s t = ((Finset.range n).prod fun v => (s v).factorial) * choices k s t := by
  induction t with
  | root => simp [assignments,choices,Nat.descFactorial_eq_factorial_mul_choose,Finset.prod_range_succ]
  | @attach n t p ih =>
    rw [assignments,ih,choices,Finset.prod_range_succ,Nat.descFactorial_eq_factorial_mul_choose]
    ac_rfl

theorem four_orders {n i j : ℕ} (h : i < j) (hj : j<n) :
    ((Finset.range n).prod fun v => (sizes i j v).factorial) = 4 := by
  classical
  have hp (v : ℕ) : (sizes i j v).factorial = (if v=i then 2 else 1)*(if v=j then 2 else 1) := by
    by_cases hi : v=i <;> by_cases he : v=j <;> simp_all [sizes,Nat.factorial]
  simp only [hp,Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq',h.trans hj,hj]

/-- Number of induced squares: fix the unordered pair of changing vertices,
take two colors there and one color elsewhere, requiring the endpoint palettes
of every tree edge to be disjoint. -/
def squareCount {n} (t : Tree n) (k : ℕ) : ℕ :=
  ((List.range n).map fun j => ((List.range j).map fun i =>
    Fintype.card (palettes k (sizes i j) t).carrier).sum).sum

theorem four_sum {α : Type} (xs : List α) (a b : α → ℕ)
    (h : ∀ x ∈ xs, a x = 4 * b x) : (xs.map a).sum = 4 * (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem four_corners {n} (t : Tree n) (k : ℕ) : squareCorners t k = 4 * squareCount t k := by
  apply four_sum
  intro j hj
  apply four_sum
  intro i hi
  simp only [card_space,card_palettes,multiplicity,
    four_orders (List.mem_range.mp hi) (List.mem_range.mp hj)]

end TreeColourFaces

end

section

namespace TreeColourFaces
open Tree

/-- Degree from the same leaf attachments used to specify the trees. -/
def degree (v : ℕ) : {n : ℕ} → Tree n → ℕ
  | _,.root => 0
  | _,@Tree.attach n t p => if v=n then 1 else degree v t + if p.val=v then 1 else 0

def leaves {n} (t : Tree n) := (List.range n).countP fun v => degree v t = 1

def first : Tree 42 :=
  (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach root 0) 1) 1) 1) 4) 5) 6) 7) 8) 9) 10) 11) 12) 13) 13) 14) 15) 16) 17) 17) 18) 18) 20) 23) 24) 24) 26) 27) 28) 28) 29) 30) 31) 31) 32) 32) 32) 34) 34) 34) 34)

theorem first_group_1 : grouped first 1 = [] := by
  rfl

theorem first_group_2 : grouped first 2 = [(⟨1,38,4,1⟩,1)] := by
  rw [grouped,first_group_1]
  decide +kernel

theorem first_group_3 : grouped first 3 = [(⟨1,38,4,1⟩,2), (⟨1,41,2,0⟩,1)] := by
  rw [grouped,first_group_2]
  decide +kernel

theorem first_group_4 : grouped first 4 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3)] := by
  rw [grouped,first_group_3]
  decide +kernel

theorem first_group_5 : grouped first 5 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,3), (⟨1,37,5,1⟩,1)] := by
  rw [grouped,first_group_4]
  decide +kernel

theorem first_group_6 : grouped first 6 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,6), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,1), (⟨1,39,3,1⟩,1)] := by
  rw [grouped,first_group_5]
  decide +kernel

theorem first_group_7 : grouped first 7 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,9), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,2), (⟨1,39,3,1⟩,2), (⟨1,39,4,0⟩,1)] := by
  rw [grouped,first_group_6]
  decide +kernel

theorem first_group_8 : grouped first 8 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,12), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,3), (⟨1,39,3,1⟩,3), (⟨1,39,4,0⟩,3)] := by
  rw [grouped,first_group_7]
  decide +kernel

theorem first_group_9 : grouped first 9 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,15), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,4), (⟨1,39,3,1⟩,4), (⟨1,39,4,0⟩,6)] := by
  rw [grouped,first_group_8]
  decide +kernel

theorem first_group_10 : grouped first 10 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,18), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,5), (⟨1,39,3,1⟩,5), (⟨1,39,4,0⟩,10)] := by
  rw [grouped,first_group_9]
  decide +kernel

theorem first_group_11 : grouped first 11 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,21), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,6), (⟨1,39,3,1⟩,6), (⟨1,39,4,0⟩,15)] := by
  rw [grouped,first_group_10]
  decide +kernel

theorem first_group_12 : grouped first 12 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,24), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,7), (⟨1,39,3,1⟩,7), (⟨1,39,4,0⟩,21)] := by
  rw [grouped,first_group_11]
  decide +kernel

theorem first_group_13 : grouped first 13 = [(⟨1,38,4,1⟩,3), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,27), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,8), (⟨1,39,3,1⟩,8), (⟨1,39,4,0⟩,28)] := by
  rw [grouped,first_group_12]
  decide +kernel

theorem first_group_14 : grouped first 14 = [(⟨1,38,4,1⟩,4), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,27), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,8), (⟨1,39,3,1⟩,8), (⟨1,39,4,0⟩,31), (⟨1,36,7,0⟩,1), (⟨1,38,5,0⟩,8)] := by
  rw [grouped,first_group_13]
  decide +kernel

theorem first_group_15 : grouped first 15 = [(⟨1,38,4,1⟩,5), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,30), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,9), (⟨1,39,3,1⟩,8), (⟨1,39,4,0⟩,40), (⟨1,36,7,0⟩,1), (⟨1,38,5,0⟩,8)] := by
  rw [grouped,first_group_14]
  decide +kernel

theorem first_group_16 : grouped first 16 = [(⟨1,38,4,1⟩,6), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,33), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,10), (⟨1,39,3,1⟩,8), (⟨1,39,4,0⟩,50), (⟨1,36,7,0⟩,1), (⟨1,38,5,0⟩,8)] := by
  rw [grouped,first_group_15]
  decide +kernel

theorem first_group_17 : grouped first 17 = [(⟨1,38,4,1⟩,6), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,36), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,11), (⟨1,39,3,1⟩,9), (⟨1,39,4,0⟩,60), (⟨1,36,7,0⟩,1), (⟨1,38,5,0⟩,9)] := by
  rw [grouped,first_group_16]
  decide +kernel

theorem first_group_18 : grouped first 18 = [(⟨1,38,4,1⟩,7), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,36), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,12), (⟨1,39,3,1⟩,9), (⟨1,39,4,0⟩,63), (⟨1,36,7,0⟩,2), (⟨1,38,5,0⟩,20)] := by
  rw [grouped,first_group_17]
  decide +kernel

theorem first_group_19 : grouped first 19 = [(⟨1,38,4,1⟩,8), (⟨1,41,2,0⟩,3), (⟨1,40,3,0⟩,36), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,14), (⟨1,39,3,1⟩,9), (⟨1,39,4,0⟩,66), (⟨1,36,7,0⟩,3), (⟨1,38,5,0⟩,31)] := by
  rw [grouped,first_group_18]
  decide +kernel

theorem first_group_20 : grouped first 20 = [(⟨1,38,4,1⟩,8), (⟨1,41,2,0⟩,6), (⟨1,40,3,0⟩,48), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,14), (⟨1,39,3,1⟩,10), (⟨1,39,4,0⟩,68), (⟨1,36,7,0⟩,3), (⟨1,38,5,0⟩,32)] := by
  rw [grouped,first_group_19]
  decide +kernel

theorem first_group_21 : grouped first 21 = [(⟨1,38,4,1⟩,9), (⟨1,41,2,0⟩,6), (⟨1,40,3,0⟩,52), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,15), (⟨1,39,3,1⟩,10), (⟨1,39,4,0⟩,80), (⟨1,36,7,0⟩,3), (⟨1,38,5,0⟩,34)] := by
  rw [grouped,first_group_20]
  decide +kernel

theorem first_group_22 : grouped first 22 = [(⟨1,38,4,1⟩,9), (⟨1,41,2,0⟩,10), (⟨1,40,3,0⟩,65), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,15), (⟨1,39,3,1⟩,11), (⟨1,39,4,0⟩,82), (⟨1,36,7,0⟩,3), (⟨1,38,5,0⟩,35)] := by
  rw [grouped,first_group_21]
  decide +kernel

theorem first_group_23 : grouped first 23 = [(⟨1,38,4,1⟩,9), (⟨1,41,2,0⟩,15), (⟨1,40,3,0⟩,78), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,15), (⟨1,39,3,1⟩,12), (⟨1,39,4,0⟩,84), (⟨1,36,7,0⟩,3), (⟨1,38,5,0⟩,36)] := by
  rw [grouped,first_group_22]
  decide +kernel

theorem first_group_24 : grouped first 24 = [(⟨1,38,4,1⟩,9), (⟨1,41,2,0⟩,15), (⟨1,40,3,0⟩,84), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,16), (⟨1,39,3,1⟩,13), (⟨1,39,4,0⟩,96), (⟨1,36,7,0⟩,3), (⟨1,38,5,0⟩,39)] := by
  rw [grouped,first_group_23]
  decide +kernel

theorem first_group_25 : grouped first 25 = [(⟨1,38,4,1⟩,10), (⟨1,41,2,0⟩,15), (⟨1,40,3,0⟩,84), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,19), (⟨1,39,3,1⟩,13), (⟨1,39,4,0⟩,102), (⟨1,36,7,0⟩,4), (⟨1,38,5,0⟩,52)] := by
  rw [grouped,first_group_24]
  decide +kernel

theorem first_group_26 : grouped first 26 = [(⟨1,38,4,1⟩,10), (⟨1,41,2,0⟩,21), (⟨1,40,3,0⟩,98), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,19), (⟨1,39,3,1⟩,14), (⟨1,39,4,0⟩,105), (⟨1,36,7,0⟩,4), (⟨1,38,5,0⟩,53)] := by
  rw [grouped,first_group_25]
  decide +kernel

theorem first_group_27 : grouped first 27 = [(⟨1,38,4,1⟩,11), (⟨1,41,2,0⟩,21), (⟨1,40,3,0⟩,105), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,20), (⟨1,39,3,1⟩,14), (⟨1,39,4,0⟩,119), (⟨1,36,7,0⟩,4), (⟨1,38,5,0⟩,56)] := by
  rw [grouped,first_group_26]
  decide +kernel

theorem first_group_28 : grouped first 28 = [(⟨1,38,4,1⟩,11), (⟨1,41,2,0⟩,21), (⟨1,40,3,0⟩,112), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,21), (⟨1,39,3,1⟩,15), (⟨1,39,4,0⟩,133), (⟨1,36,7,0⟩,4), (⟨1,38,5,0⟩,60)] := by
  rw [grouped,first_group_27]
  decide +kernel

theorem first_group_29 : grouped first 29 = [(⟨1,38,4,1⟩,12), (⟨1,41,2,0⟩,21), (⟨1,40,3,0⟩,112), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,25), (⟨1,39,3,1⟩,15), (⟨1,39,4,0⟩,140), (⟨1,36,7,0⟩,5), (⟨1,38,5,0⟩,75)] := by
  rw [grouped,first_group_28]
  decide +kernel

theorem first_group_30 : grouped first 30 = [(⟨1,38,4,1⟩,13), (⟨1,41,2,0⟩,21), (⟨1,40,3,0⟩,119), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,26), (⟨1,39,3,1⟩,15), (⟨1,39,4,0⟩,156), (⟨1,36,7,0⟩,5), (⟨1,38,5,0⟩,79)] := by
  rw [grouped,first_group_29]
  decide +kernel

theorem first_group_31 : grouped first 31 = [(⟨1,38,4,1⟩,14), (⟨1,41,2,0⟩,21), (⟨1,40,3,0⟩,126), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,27), (⟨1,39,3,1⟩,15), (⟨1,39,4,0⟩,173), (⟨1,36,7,0⟩,5), (⟨1,38,5,0⟩,83)] := by
  rw [grouped,first_group_30]
  decide +kernel

theorem first_group_32 : grouped first 32 = [(⟨1,38,4,1⟩,15), (⟨1,41,2,0⟩,21), (⟨1,40,3,0⟩,126), (⟨1,37,5,1⟩,1), (⟨1,37,6,0⟩,32), (⟨1,39,3,1⟩,15), (⟨1,39,4,0⟩,180), (⟨1,36,7,0⟩,6), (⟨1,38,5,0⟩,100)] := by
  rw [grouped,first_group_31]
  decide +kernel

theorem first_group_33 : grouped first 33 = [(⟨1,38,4,1⟩,15), (⟨1,41,2,0⟩,21), (⟨1,40,3,0⟩,126), (⟨1,37,5,1⟩,2), (⟨1,37,6,0⟩,49), (⟨1,39,3,1⟩,15), (⟨1,39,4,0⟩,180), (⟨1,36,7,0⟩,12), (⟨1,38,5,0⟩,107), (⟨1,35,8,0⟩,1)] := by
  rw [grouped,first_group_32]
  decide +kernel

theorem first_group_34 : grouped first 34 = [(⟨1,38,4,1⟩,15), (⟨1,41,2,0⟩,28), (⟨1,40,3,0⟩,144), (⟨1,37,5,1⟩,2), (⟨1,37,6,0⟩,49), (⟨1,39,3,1⟩,16), (⟨1,39,4,0⟩,185), (⟨1,36,7,0⟩,12), (⟨1,38,5,0⟩,109), (⟨1,35,8,0⟩,1)] := by
  rw [grouped,first_group_33]
  decide +kernel

theorem first_group_35 : grouped first 35 = [(⟨1,38,4,1⟩,15), (⟨1,41,2,0⟩,28), (⟨1,40,3,0⟩,144), (⟨1,37,5,1⟩,2), (⟨1,37,6,0⟩,57), (⟨1,39,3,1⟩,16), (⟨1,39,4,0⟩,185), (⟨1,36,7,0⟩,30), (⟨1,38,5,0⟩,109), (⟨1,35,8,0⟩,6), (⟨1,34,9,0⟩,2), (⟨1,35,7,1⟩,1)] := by
  rw [grouped,first_group_34]
  decide +kernel

theorem first_group_36 : grouped first 36 = [(⟨1,38,4,1⟩,16), (⟨1,41,2,0⟩,36), (⟨1,40,3,0⟩,162), (⟨1,37,5,1⟩,2), (⟨1,37,6,0⟩,58), (⟨1,39,3,1⟩,16), (⟨1,39,4,0⟩,191), (⟨1,36,7,0⟩,30), (⟨1,38,5,0⟩,110), (⟨1,35,8,0⟩,6), (⟨1,34,9,0⟩,2), (⟨1,35,7,1⟩,1)] := by
  rw [grouped,first_group_35]
  decide +kernel

theorem first_group_37 : grouped first 37 = [(⟨1,38,4,1⟩,17), (⟨1,41,2,0⟩,45), (⟨1,40,3,0⟩,180), (⟨1,37,5,1⟩,2), (⟨1,37,6,0⟩,59), (⟨1,39,3,1⟩,16), (⟨1,39,4,0⟩,197), (⟨1,36,7,0⟩,30), (⟨1,38,5,0⟩,111), (⟨1,35,8,0⟩,6), (⟨1,34,9,0⟩,2), (⟨1,35,7,1⟩,1)] := by
  rw [grouped,first_group_36]
  decide +kernel

theorem first_group_38 : grouped first 38 = [(⟨1,38,4,1⟩,18), (⟨1,41,2,0⟩,55), (⟨1,40,3,0⟩,198), (⟨1,37,5,1⟩,2), (⟨1,37,6,0⟩,60), (⟨1,39,3,1⟩,16), (⟨1,39,4,0⟩,203), (⟨1,36,7,0⟩,30), (⟨1,38,5,0⟩,112), (⟨1,35,8,0⟩,6), (⟨1,34,9,0⟩,2), (⟨1,35,7,1⟩,1)] := by
  rw [grouped,first_group_37]
  decide +kernel

theorem first_group_39 : grouped first 39 = [(⟨1,38,4,1⟩,18), (⟨1,41,2,0⟩,66), (⟨1,40,3,0⟩,216), (⟨1,37,5,1⟩,3), (⟨1,37,6,0⟩,60), (⟨1,39,3,1⟩,16), (⟨1,39,4,0⟩,209), (⟨1,36,7,0⟩,30), (⟨1,38,5,0⟩,114), (⟨1,35,8,0⟩,6), (⟨1,34,9,0⟩,2), (⟨1,35,7,1⟩,1)] := by
  rw [grouped,first_group_38]
  decide +kernel

theorem first_group_40 : grouped first 40 = [(⟨1,38,4,1⟩,18), (⟨1,41,2,0⟩,78), (⟨1,40,3,0⟩,234), (⟨1,37,5,1⟩,4), (⟨1,37,6,0⟩,60), (⟨1,39,3,1⟩,16), (⟨1,39,4,0⟩,215), (⟨1,36,7,0⟩,30), (⟨1,38,5,0⟩,116), (⟨1,35,8,0⟩,6), (⟨1,34,9,0⟩,2), (⟨1,35,7,1⟩,1)] := by
  rw [grouped,first_group_39]
  decide +kernel

theorem first_group_41 : grouped first 41 = [(⟨1,38,4,1⟩,18), (⟨1,41,2,0⟩,91), (⟨1,40,3,0⟩,252), (⟨1,37,5,1⟩,5), (⟨1,37,6,0⟩,60), (⟨1,39,3,1⟩,16), (⟨1,39,4,0⟩,221), (⟨1,36,7,0⟩,30), (⟨1,38,5,0⟩,118), (⟨1,35,8,0⟩,6), (⟨1,34,9,0⟩,2), (⟨1,35,7,1⟩,1)] := by
  rw [grouped,first_group_40]
  decide +kernel

theorem first_group_42 : grouped first 42 = [(⟨1,38,4,1⟩,18), (⟨1,41,2,0⟩,105), (⟨1,40,3,0⟩,270), (⟨1,37,5,1⟩,6), (⟨1,37,6,0⟩,60), (⟨1,39,3,1⟩,16), (⟨1,39,4,0⟩,227), (⟨1,36,7,0⟩,30), (⟨1,38,5,0⟩,120), (⟨1,35,8,0⟩,6), (⟨1,34,9,0⟩,2), (⟨1,35,7,1⟩,1)] := by
  rw [grouped,first_group_41]
  decide +kernel

def second : Tree 42 :=
  (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach (attach root 0) 1) 2) 2) 3) 3) 4) 4) 5) 6) 6) 8) 8) 8) 10) 10) 11) 11) 12) 13) 14) 14) 14) 14) 15) 16) 17) 18) 18) 21) 22) 23) 24) 28) 29) 29) 35) 36) 36) 38) 39)

theorem second_group_1 : grouped second 1 = [] := by
  rfl

theorem second_group_2 : grouped second 2 = [(⟨1,40,2,1⟩,1)] := by
  rw [grouped,second_group_1]
  decide +kernel

theorem second_group_3 : grouped second 3 = [(⟨1,40,2,1⟩,1), (⟨1,39,4,0⟩,1), (⟨1,38,4,1⟩,1)] := by
  rw [grouped,second_group_2]
  decide +kernel

theorem second_group_4 : grouped second 4 = [(⟨1,40,2,1⟩,1), (⟨1,39,4,0⟩,2), (⟨1,38,4,1⟩,1), (⟨1,38,5,0⟩,1), (⟨1,37,5,1⟩,1)] := by
  rw [grouped,second_group_3]
  decide +kernel

theorem second_group_5 : grouped second 5 = [(⟨1,40,2,1⟩,1), (⟨1,39,4,0⟩,3), (⟨1,38,4,1⟩,1), (⟨1,38,5,0⟩,2), (⟨1,37,5,1⟩,2), (⟨1,37,6,0⟩,1)] := by
  rw [grouped,second_group_4]
  decide +kernel

theorem second_group_6 : grouped second 6 = [(⟨1,40,2,1⟩,1), (⟨1,39,4,0⟩,4), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,4), (⟨1,37,5,1⟩,2), (⟨1,37,6,0⟩,1), (⟨1,40,3,0⟩,1)] := by
  rw [grouped,second_group_5]
  decide +kernel

theorem second_group_7 : grouped second 7 = [(⟨1,40,2,1⟩,1), (⟨1,39,4,0⟩,5), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,6), (⟨1,37,5,1⟩,3), (⟨1,37,6,0⟩,3), (⟨1,40,3,0⟩,1)] := by
  rw [grouped,second_group_6]
  decide +kernel

theorem second_group_8 : grouped second 8 = [(⟨1,40,2,1⟩,1), (⟨1,39,4,0⟩,8), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,6), (⟨1,37,5,1⟩,3), (⟨1,37,6,0⟩,3), (⟨1,40,3,0⟩,3), (⟨1,41,2,0⟩,1), (⟨1,39,3,1⟩,1)] := by
  rw [grouped,second_group_7]
  decide +kernel

theorem second_group_9 : grouped second 9 = [(⟨1,40,2,1⟩,1), (⟨1,39,4,0⟩,8), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,8), (⟨1,37,5,1⟩,3), (⟨1,37,6,0⟩,5), (⟨1,40,3,0⟩,3), (⟨1,41,2,0⟩,1), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,3), (⟨1,36,6,1⟩,1)] := by
  rw [grouped,second_group_8]
  decide +kernel

theorem second_group_10 : grouped second 10 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,12), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,9), (⟨1,37,5,1⟩,3), (⟨1,37,6,0⟩,5), (⟨1,40,3,0⟩,4), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,3), (⟨1,36,6,1⟩,1)] := by
  rw [grouped,second_group_9]
  decide +kernel

theorem second_group_11 : grouped second 11 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,15), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,11), (⟨1,37,5,1⟩,4), (⟨1,37,6,0⟩,8), (⟨1,40,3,0⟩,4), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,4), (⟨1,36,6,1⟩,1)] := by
  rw [grouped,second_group_10]
  decide +kernel

theorem second_group_12 : grouped second 12 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,18), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,13), (⟨1,37,5,1⟩,5), (⟨1,37,6,0⟩,12), (⟨1,40,3,0⟩,4), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,5), (⟨1,36,6,1⟩,1)] := by
  rw [grouped,second_group_11]
  decide +kernel

theorem second_group_13 : grouped second 13 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,20), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,19), (⟨1,37,5,1⟩,6), (⟨1,37,6,0⟩,12), (⟨1,40,3,0⟩,7), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,5), (⟨1,36,6,1⟩,1)] := by
  rw [grouped,second_group_12]
  decide +kernel

theorem second_group_14 : grouped second 14 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,23), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,25), (⟨1,37,5,1⟩,7), (⟨1,37,6,0⟩,12), (⟨1,40,3,0⟩,10), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,5), (⟨1,36,6,1⟩,1)] := by
  rw [grouped,second_group_13]
  decide +kernel

theorem second_group_15 : grouped second 15 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,23), (⟨1,38,4,1⟩,2), (⟨1,38,5,0⟩,25), (⟨1,37,5,1⟩,7), (⟨1,37,6,0⟩,15), (⟨1,40,3,0⟩,10), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,9), (⟨1,36,6,1⟩,1), (⟨1,35,8,0⟩,6), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_14]
  decide +kernel

theorem second_group_16 : grouped second 16 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,27), (⟨1,38,4,1⟩,3), (⟨1,38,5,0⟩,30), (⟨1,37,5,1⟩,7), (⟨1,37,6,0⟩,16), (⟨1,40,3,0⟩,13), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,10), (⟨1,36,6,1⟩,1), (⟨1,35,8,0⟩,6), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_15]
  decide +kernel

theorem second_group_17 : grouped second 17 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,32), (⟨1,38,4,1⟩,4), (⟨1,38,5,0⟩,35), (⟨1,37,5,1⟩,7), (⟨1,37,6,0⟩,17), (⟨1,40,3,0⟩,16), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,11), (⟨1,36,6,1⟩,1), (⟨1,35,8,0⟩,6), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_16]
  decide +kernel

theorem second_group_18 : grouped second 18 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,38), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,40), (⟨1,37,5,1⟩,7), (⟨1,37,6,0⟩,18), (⟨1,40,3,0⟩,19), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,12), (⟨1,36,6,1⟩,1), (⟨1,35,8,0⟩,6), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_17]
  decide +kernel

theorem second_group_19 : grouped second 19 = [(⟨1,40,2,1⟩,2), (⟨1,39,4,0⟩,41), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,47), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,23), (⟨1,40,3,0⟩,19), (⟨1,41,2,0⟩,3), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,1), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_18]
  decide +kernel

theorem second_group_20 : grouped second 20 = [(⟨1,40,2,1⟩,3), (⟨1,39,4,0⟩,48), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,48), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,24), (⟨1,40,3,0⟩,25), (⟨1,41,2,0⟩,6), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,1), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_19]
  decide +kernel

theorem second_group_21 : grouped second 21 = [(⟨1,40,2,1⟩,4), (⟨1,39,4,0⟩,55), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,49), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,25), (⟨1,40,3,0⟩,31), (⟨1,41,2,0⟩,10), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,1), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_20]
  decide +kernel

theorem second_group_22 : grouped second 22 = [(⟨1,40,2,1⟩,4), (⟨1,39,4,0⟩,62), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,56), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,26), (⟨1,40,3,0⟩,36), (⟨1,41,2,0⟩,10), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,2), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_21]
  decide +kernel

theorem second_group_23 : grouped second 23 = [(⟨1,40,2,1⟩,4), (⟨1,39,4,0⟩,70), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,63), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,27), (⟨1,40,3,0⟩,41), (⟨1,41,2,0⟩,10), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,3), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_22]
  decide +kernel

theorem second_group_24 : grouped second 24 = [(⟨1,40,2,1⟩,4), (⟨1,39,4,0⟩,79), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,70), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,28), (⟨1,40,3,0⟩,46), (⟨1,41,2,0⟩,10), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,4), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_23]
  decide +kernel

theorem second_group_25 : grouped second 25 = [(⟨1,40,2,1⟩,4), (⟨1,39,4,0⟩,89), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,77), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,29), (⟨1,40,3,0⟩,51), (⟨1,41,2,0⟩,10), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_24]
  decide +kernel

theorem second_group_26 : grouped second 26 = [(⟨1,40,2,1⟩,5), (⟨1,39,4,0⟩,96), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,78), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,30), (⟨1,40,3,0⟩,61), (⟨1,41,2,0⟩,15), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_25]
  decide +kernel

theorem second_group_27 : grouped second 27 = [(⟨1,40,2,1⟩,6), (⟨1,39,4,0⟩,103), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,79), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,31), (⟨1,40,3,0⟩,71), (⟨1,41,2,0⟩,21), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_26]
  decide +kernel

theorem second_group_28 : grouped second 28 = [(⟨1,40,2,1⟩,7), (⟨1,39,4,0⟩,110), (⟨1,38,4,1⟩,5), (⟨1,38,5,0⟩,80), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,32), (⟨1,40,3,0⟩,81), (⟨1,41,2,0⟩,28), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,13), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_27]
  decide +kernel

theorem second_group_29 : grouped second 29 = [(⟨1,40,2,1⟩,7), (⟨1,39,4,0⟩,121), (⟨1,38,4,1⟩,6), (⟨1,38,5,0⟩,86), (⟨1,37,5,1⟩,8), (⟨1,37,6,0⟩,33), (⟨1,40,3,0⟩,89), (⟨1,41,2,0⟩,28), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,14), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,7), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_28]
  decide +kernel

theorem second_group_30 : grouped second 30 = [(⟨1,40,2,1⟩,7), (⟨1,39,4,0⟩,129), (⟨1,38,4,1⟩,6), (⟨1,38,5,0⟩,98), (⟨1,37,5,1⟩,9), (⟨1,37,6,0⟩,39), (⟨1,40,3,0⟩,89), (⟨1,41,2,0⟩,28), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,15), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,8), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_29]
  decide +kernel

theorem second_group_31 : grouped second 31 = [(⟨1,40,2,1⟩,8), (⟨1,39,4,0⟩,137), (⟨1,38,4,1⟩,6), (⟨1,38,5,0⟩,99), (⟨1,37,5,1⟩,9), (⟨1,37,6,0⟩,40), (⟨1,40,3,0⟩,100), (⟨1,41,2,0⟩,36), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,15), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,8), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_30]
  decide +kernel

theorem second_group_32 : grouped second 32 = [(⟨1,40,2,1⟩,9), (⟨1,39,4,0⟩,145), (⟨1,38,4,1⟩,6), (⟨1,38,5,0⟩,100), (⟨1,37,5,1⟩,9), (⟨1,37,6,0⟩,41), (⟨1,40,3,0⟩,111), (⟨1,41,2,0⟩,45), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,15), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,8), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_31]
  decide +kernel

theorem second_group_33 : grouped second 33 = [(⟨1,40,2,1⟩,10), (⟨1,39,4,0⟩,153), (⟨1,38,4,1⟩,6), (⟨1,38,5,0⟩,101), (⟨1,37,5,1⟩,9), (⟨1,37,6,0⟩,42), (⟨1,40,3,0⟩,122), (⟨1,41,2,0⟩,55), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,15), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,8), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_32]
  decide +kernel

theorem second_group_34 : grouped second 34 = [(⟨1,40,2,1⟩,11), (⟨1,39,4,0⟩,161), (⟨1,38,4,1⟩,6), (⟨1,38,5,0⟩,102), (⟨1,37,5,1⟩,9), (⟨1,37,6,0⟩,43), (⟨1,40,3,0⟩,133), (⟨1,41,2,0⟩,66), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,15), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,8), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_33]
  decide +kernel

theorem second_group_35 : grouped second 35 = [(⟨1,40,2,1⟩,12), (⟨1,39,4,0⟩,169), (⟨1,38,4,1⟩,6), (⟨1,38,5,0⟩,103), (⟨1,37,5,1⟩,9), (⟨1,37,6,0⟩,44), (⟨1,40,3,0⟩,144), (⟨1,41,2,0⟩,78), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,15), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,8), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_34]
  decide +kernel

theorem second_group_36 : grouped second 36 = [(⟨1,40,2,1⟩,12), (⟨1,39,4,0⟩,181), (⟨1,38,4,1⟩,7), (⟨1,38,5,0⟩,110), (⟨1,37,5,1⟩,9), (⟨1,37,6,0⟩,45), (⟨1,40,3,0⟩,157), (⟨1,41,2,0⟩,78), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,16), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,8), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_35]
  decide +kernel

theorem second_group_37 : grouped second 37 = [(⟨1,40,2,1⟩,12), (⟨1,39,4,0⟩,194), (⟨1,38,4,1⟩,7), (⟨1,38,5,0⟩,123), (⟨1,37,5,1⟩,10), (⟨1,37,6,0⟩,52), (⟨1,40,3,0⟩,157), (⟨1,41,2,0⟩,78), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,17), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,9), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_36]
  decide +kernel

theorem second_group_38 : grouped second 38 = [(⟨1,40,2,1⟩,13), (⟨1,39,4,0⟩,203), (⟨1,38,4,1⟩,7), (⟨1,38,5,0⟩,124), (⟨1,37,5,1⟩,10), (⟨1,37,6,0⟩,53), (⟨1,40,3,0⟩,169), (⟨1,41,2,0⟩,91), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,17), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,9), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_37]
  decide +kernel

theorem second_group_39 : grouped second 39 = [(⟨1,40,2,1⟩,13), (⟨1,39,4,0⟩,216), (⟨1,38,4,1⟩,8), (⟨1,38,5,0⟩,132), (⟨1,37,5,1⟩,10), (⟨1,37,6,0⟩,54), (⟨1,40,3,0⟩,183), (⟨1,41,2,0⟩,91), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,18), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,9), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_38]
  decide +kernel

theorem second_group_40 : grouped second 40 = [(⟨1,40,2,1⟩,13), (⟨1,39,4,0⟩,230), (⟨1,38,4,1⟩,9), (⟨1,38,5,0⟩,140), (⟨1,37,5,1⟩,10), (⟨1,37,6,0⟩,55), (⟨1,40,3,0⟩,197), (⟨1,41,2,0⟩,91), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,19), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,9), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_39]
  decide +kernel

theorem second_group_41 : grouped second 41 = [(⟨1,40,2,1⟩,14), (⟨1,39,4,0⟩,239), (⟨1,38,4,1⟩,9), (⟨1,38,5,0⟩,141), (⟨1,37,5,1⟩,10), (⟨1,37,6,0⟩,56), (⟨1,40,3,0⟩,211), (⟨1,41,2,0⟩,105), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,19), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,9), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_40]
  decide +kernel

theorem second_group_42 : grouped second 42 = [(⟨1,40,2,1⟩,15), (⟨1,39,4,0⟩,248), (⟨1,38,4,1⟩,9), (⟨1,38,5,0⟩,142), (⟨1,37,5,1⟩,10), (⟨1,37,6,0⟩,57), (⟨1,40,3,0⟩,225), (⟨1,41,2,0⟩,120), (⟨1,39,3,1⟩,1), (⟨1,36,7,0⟩,19), (⟨1,36,6,1⟩,5), (⟨1,35,8,0⟩,9), (⟨1,34,8,1⟩,1)] := by
  rw [grouped,second_group_41]
  decide +kernel

theorem leaf_counts : leaves first = 15 ∧ leaves second = 16 := by decide +kernel

theorem equal_squares (k : ℕ) : squareCorners first k = squareCorners second k := by
  unfold squareCorners
  rw [← grouped_counts,← grouped_counts]
  rw [first_group_42,second_group_42]
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Factors.value]
  rcases k with _ | k
  · decide +kernel
  rcases k with _ | k
  · decide +kernel
  rcases k with _ | k
  · decide +kernel
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.add_sub_cancel_right,
    Nat.add_sub_add_right,Nat.reduceSubDiff]
  ring

theorem counterexample : (∀ k, squareCorners first k / 4 = squareCorners second k / 4) ∧
    leaves first ≠ leaves second :=
  ⟨fun k => congrArg (· / 4) (equal_squares k), by rw [leaf_counts.1,leaf_counts.2]; decide⟩

end TreeColourFaces

end

section

namespace TreeColourFaces

/-- A box of palettes gives only proper colorings exactly when its adjacent
palettes are disjoint. The vertex relation is the edge relation of any
loopless graph, including the parent edges of the trees. -/
theorem proper_box_iff {V C : Type*} (edge : V → V → Prop)
    (S : V → Set C) (hne : ∀ v, (S v).Nonempty) :
    (∀ f : V → C, (∀ v, f v ∈ S v) → ∀ u v, edge u v → f u ≠ f v) ↔
    ∀ u v, edge u v → Disjoint (S u) (S v) := by
  classical
  constructor
  · intro h u v e
    rw [Set.disjoint_left]
    intro c hu hv
    let f : V → C := fun w => if w=u ∨ w=v then c else (hne w).choose
    have ok (w : V) : f w ∈ S w := by
      dsimp [f]
      split
      · rename_i hw
        rcases hw with rfl | rfl <;> assumption
      · exact (hne w).choose_spec
    have no := h f ok u v e
    simp [f] at no
  · intro h f ok u v e he
    exact Set.disjoint_left.mp (h u v e) (ok u) (he ▸ ok v)

def Change {V C : Type*} (f g : V → C) := ∃ i, ChangesOnly f g i

/-- Every induced square in any induced subgraph of a Hamming graph is
a coordinate rectangle. The two neighbors of the distinguished corner
identify both varying vertices and their alternate colors. -/
theorem induced_square_rectangle {V C : Type*} (a b c d : V → C)
    (ab : Change a b) (ad : Change a d) (bc : Change b c) (dc : Change d c)
    (ac : a ≠ c) (bd : b ≠ d) (chordless : ¬Change b d) :
    ∃ i j, i ≠ j ∧ ChangesOnly a b i ∧ ChangesOnly a d j ∧
      ChangesOnly b c j ∧ ChangesOnly d c i ∧
      c i=b i ∧ c j=d j ∧ ∀ l, l≠i → l≠j → c l=a l := by
  obtain ⟨i,hi⟩ := ab
  obtain ⟨j,hj⟩ := ad
  obtain ⟨u,hu⟩ := bc
  obtain ⟨v,hv⟩ := dc
  have ij : i≠j := by
    rintro rfl
    have outside (w) (hw : w≠i) : b w=d w := (hi.2 w hw).symm.trans (hj.2 w hw)
    apply chordless
    refine ⟨i,?_,outside⟩
    intro he
    apply bd
    ext w
    by_cases hw : w=i
    · simpa [hw] using he
    · exact outside w hw
  obtain ⟨rfl,rfl,h₁,h₂,h₃⟩ := square_coordinates a b c d i j u v hi hj hu hv ij ac
  exact ⟨_,_,ij,hi,hj,hu,hv,h₁,h₂,h₃⟩

/-- The unordered vertex pairs which are edges, with the earlier endpoint first. -/
def edgePairs : {n : ℕ} → Tree n → List (ℕ × ℕ)
  | _,.root => []
  | _,@Tree.attach n t p => (p.val,n) :: edgePairs t

/-- The coefficient with one internal edge and the specified boundary size
in the generalized degree data on subsets of two vertices. -/
def twoData {n} (t : Tree n) (d : ℕ) :=
  (edgePairs t).countP fun p => degree p.1 t + degree p.2 t = d+2

/-- An edge in the chromatic graph corresponds to a two-element palette at
exactly one vertex, with singleton palettes at all other vertices. -/
def chromaticPairs {n} (t : Tree n) (k : ℕ) :=
  ((List.range n).map fun i => Fintype.card (palettes k (sizes i i) t).carrier).sum

theorem unequal_data : twoData first 1 = 0 ∧ twoData second 1 = 15 := by decide +kernel

theorem pair_counts : chromaticPairs first 3 = 85143431675904 ∧
    chromaticPairs second 3 = 85555748536320 := by
  simp only [chromaticPairs,card_palettes]
  decide +kernel

theorem square_counts (k : ℕ) : squareCount first k = squareCount second k := by
  have h := equal_squares k
  rw [four_corners,four_corners] at h
  omega

/-- One pair of trees refutes both proposed implications from chromatic squares. -/
theorem both_implications_fail :
    (∀ k, squareCount first k = squareCount second k) ∧
    leaves first ≠ leaves second ∧
    chromaticPairs first 3 ≠ chromaticPairs second 3 ∧
    twoData first 1 ≠ twoData second 1 :=
  ⟨square_counts, counterexample.2,
    by rw [pair_counts.1,pair_counts.2]; decide,
    by rw [unequal_data.1,unequal_data.2]; decide⟩

end TreeColourFaces

end
