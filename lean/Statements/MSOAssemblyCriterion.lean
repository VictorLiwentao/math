module

public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Option
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Abel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

section
namespace ForestLogic
open Finset
open scoped Pointwise

variable {M : Type*} [AddCommMonoid M] [Fintype M] [DecidableEq M]

def mass (f : M→ℕ) := ∑ x,f x
def evaluate (f : M→ℕ) : M := ∑ x,f x • x

def bump (f : M→ℕ) (a x : M) := f x + if x=a then 1 else 0

theorem mass_bump (f : M→ℕ) (a : M) : mass (bump f a)=mass f+1 := by
  simp [mass,bump,Finset.sum_add_distrib,Finset.sum_ite_eq']

theorem eval_bump (f : M→ℕ) (a : M) : evaluate (bump f a)=evaluate f+a := by
  simp [evaluate,bump,add_nsmul,ite_smul,Finset.sum_add_distrib,Finset.sum_ite_eq',one_nsmul]

theorem peel (f : M→ℕ) {a : M} (h : 0<f a) :
    ∃ g,f=bump g a ∧ g a+1=f a := by
  let g := Function.update f a (f a-1)
  refine ⟨g,funext fun x => ?_,by simp [g];omega⟩
  by_cases e : x=a
  · subst x;simp [bump,g];omega
  · simp [g,bump,e]

theorem large_bucket (f : M→ℕ) {k} (h : Fintype.card M*k<mass f) :
    ∃ a,k<f a := by
  by_contra! bad
  have le : ∑ a,f a≤∑ _a:M,k := Finset.sum_le_sum (fun x _ => bad x)
  simp [mass,Nat.mul_comm] at h le
  omega

theorem power_membership (s : Finset M) (n : ℕ) (x : M) :
    x∈n • s ↔ ∃ f : M→ℕ,mass f=n ∧ (∀ a,0<f a→a∈s) ∧ evaluate f=x := by
  classical
  induction n generalizing x with
  | zero =>
    constructor
    · intro h
      have e : x=0 := by simpa using h
      exact ⟨fun _ => 0,by simp [mass],by simp,by simp [evaluate,e]⟩
    · rintro ⟨f,h,_,rfl⟩
      have eq (a) : f a=0 := Nat.eq_zero_of_le_zero (h ▸ (Finset.single_le_sum
        (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a) : f a≤mass f))
      simp [evaluate,eq]
  | succ n ih =>
    rw [succ_nsmul,Finset.mem_add]
    constructor
    · rintro ⟨v,hv,a,ha,rfl⟩
      obtain ⟨f,h,support,rfl⟩ := (ih v).mp hv
      refine ⟨bump f a,by rw [mass_bump,h],?_,eval_bump ..⟩
      intro b hb;by_cases e : b=a
      · exact e ▸ ha
      · exact support b (by simpa [bump,e] using hb)
    · rintro ⟨f,h,support,rfl⟩
      obtain ⟨a,pos⟩ := large_bucket f (k:=0) (by simp [h])
      obtain ⟨g,e,_⟩ := peel f pos
      have ga : mass g=n := by rw [e,mass_bump] at h;omega
      have supp (b) (hb : 0<g b) := support b (by rw [e];exact hb.trans_le (Nat.le_add_right ..))
      refine ⟨evaluate g,(ih _).mpr ⟨g,ga,supp,rfl⟩,a,support a pos,?_⟩
      rw [e,eval_bump]

/-- A common index at which every power of every element has stabilized. -/
def Stable (M : Type*) [AddCommMonoid M] (k : ℕ) := ∀ x : M,k • x=(k+1) • x

theorem stable_above {k n : ℕ} (h : Stable M k) (le : k≤n) : Stable M n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  intro x
  calc
    (k+d) • x = k • x + d • x := add_nsmul ..
    _ = (k+1) • x + d • x := congrArg (· + d • x) (h x)
    _ = (k+d+1) • x := by rw [←add_nsmul];congr 1;omega

/-- In a finite commutative aperiodic monoid, pointwise set addition also
has a uniform stabilization index. This treats an arbitrary set move across
an arbitrary number of identical components. -/
theorem powerset_stable {k : ℕ} (h : Stable M k) :
    Stable (Finset M) (Fintype.card M*k+1) := by
  classical
  let N := Fintype.card M*k+1
  intro s
  apply Finset.ext
  intro x
  change x∈N • s ↔ x∈(N+1) • s
  rw [power_membership,power_membership]
  constructor
  · rintro ⟨f,m,supp,rfl⟩
    obtain ⟨a,high⟩ := large_bucket f (k:=k) (by rw [m];exact Nat.lt_succ_self _)
    have ins := stable_above h high.le a
    have same : evaluate f+a=evaluate f := by
      obtain ⟨g,e,ga⟩ := peel f (by omega : 0<f a)
      have stop := stable_above h (show k≤g a by omega) a
      have local_ : g a • a+a=g a • a := by rw [←succ_nsmul];exact stop.symm
      unfold evaluate
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a),add_assoc]
      have used : f a • a+a=f a • a := by rw [←succ_nsmul];exact ins.symm
      rw [used]
    refine ⟨bump f a,by rw [mass_bump,m],?_,by rw [eval_bump,same]⟩
    intro b hb;by_cases e : b=a
    · subst b;exact supp _ (by omega)
    · exact supp b (by simpa [bump,e] using hb)
  · rintro ⟨f,m,supp,rfl⟩
    obtain ⟨a,high⟩ := large_bucket f (k:=k) (by rw [m];dsimp [N];omega)
    obtain ⟨g,e,ga⟩ := peel f (by omega : 0<f a)
    have stop := stable_above h (show k≤g a by omega) a
    have same : evaluate g+a=evaluate g := by
      unfold evaluate
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a),add_assoc]
      have sa : g a • a+a=g a • a := by rw [←succ_nsmul];exact stop.symm
      rw [sa]
    refine ⟨g,by rw [e,mass_bump] at m;omega,?_,by rw [e,eval_bump,same]⟩
    intro b hb;apply supp;rw [e];exact hb.trans_le (Nat.le_add_right ..)

end ForestLogic
end

section
namespace ForestLogic
open Finset
open scoped Pointwise

/-- Counting up to two detects whether a marked subset is a singleton. -/
inductive Cut | empty | one | many
deriving DecidableEq

instance : Fintype Cut := ⟨{.empty,.one,.many},by intro x;cases x <;> simp⟩

def Cut.plus : Cut→Cut→Cut
  | .empty,b => b
  | a,.empty => a
  | _,_ => .many

instance : Zero Cut := ⟨.empty⟩
instance : Add Cut := ⟨Cut.plus⟩

instance : AddCommMonoid Cut where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul := nsmulRec

def cut : ℕ→Cut
  | 0 => .empty
  | 1 => .one
  | _+2 => .many

theorem cut_add (a b : ℕ) : cut (a+b)=cut a + cut b := by
  cases a with
  | zero => cases b <;> simp [cut,zero_add] <;> rfl
  | succ a =>
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => cases b <;> rfl
    | succ a =>
      cases b with
      | zero => rfl
      | succ b => cases b <;> simp [Nat.succ_add,cut] <;> rfl

inductive Test (p : ℕ)
  | size : Fin p→Test p
  | outside : Fin p→Fin p→Test p
  | adjacent : Fin p→Fin p→Test p
deriving DecidableEq

instance (p : ℕ) : Fintype (Test p) where
  elems := (univ.image Test.size) ∪ ((univ : Finset (Fin p×Fin p)).image (fun z => Test.outside z.1 z.2)) ∪
    ((univ : Finset (Fin p×Fin p)).image (fun z => Test.adjacent z.1 z.2))
  complete t := by cases t <;> simp

abbrev Observation (p : ℕ) := Test p→Cut

/-- A finite graph equipped with p named vertex subsets. -/
structure Piece (p : ℕ) where
  vertices : ℕ
  edge : Fin vertices→Fin vertices→Prop
  mark : Fin p→Fin vertices→Prop

noncomputable def observe (G : Piece p) : Observation p := by
  classical exact fun
    | .size i => cut (Fintype.card {x // G.mark i x})
    | .outside i j => cut (Fintype.card {x // G.mark i x ∧ ¬G.mark j x})
    | .adjacent i j => cut (Fintype.card {v : Fin G.vertices×Fin G.vertices //
        G.mark i v.1 ∧ G.mark j v.2 ∧ G.edge v.1 v.2})

def marked (G : Piece p) (U : Finset (Fin G.vertices)) : Piece (p+1) where
  vertices := G.vertices
  edge := G.edge
  mark := Fin.cases (·∈U) G.mark

/-- A rank type records the atomic diagram and, at positive rank, every
type reachable by interpreting one more monadic variable. -/
def RankType : ℕ→ℕ→Type
  | 0,p => Observation p
  | q+1,p => Observation p × Finset (RankType q (p+1))

noncomputable instance rankDec (q p : ℕ) : DecidableEq (RankType q p) := Classical.decEq _

noncomputable instance rankFinite : ∀ q p,Fintype (RankType q p)
  | 0,p => inferInstanceAs (Fintype (Observation p))
  | q+1,p =>
    letI := rankFinite q (p+1)
    inferInstanceAs (Fintype (Observation p × Finset (RankType q (p+1))))

noncomputable instance rankAdd : ∀ q p,AddCommMonoid (RankType q p)
  | 0,p => inferInstanceAs (AddCommMonoid (Observation p))
  | q+1,p =>
    letI := rankAdd q (p+1)
    inferInstanceAs (AddCommMonoid (Observation p × Finset (RankType q (p+1))))

noncomputable def typeOf : (q : ℕ) → {p : ℕ} → Piece p → RankType q p
  | 0,_,G => observe G
  | q+1,_,G => (observe G,univ.image (fun U : Finset (Fin G.vertices) => typeOf q (marked G U)))

theorem stable_observations (p : ℕ) : Stable (Observation p) 2 := by
  intro x;funext t;change 2 • x t=3 • x t;cases x t <;> rfl

/-- This common bound is independent of the graph or the sentence. -/
noncomputable def threshold : ℕ→ℕ→ℕ
  | 0,_ => 2
  | q+1,p => max 2 (Fintype.card (RankType q (p+1))*threshold q (p+1)+1)

theorem stable_types : ∀ q p,Stable (RankType q p) (threshold q p)
  | 0,p => stable_observations p
  | q+1,p => by
    intro x
    apply Prod.ext
    · exact stable_above (stable_observations p) (Nat.le_max_left ..) x.1
    · exact stable_above (powerset_stable (stable_types q (p+1))) (Nat.le_max_right ..) x.2

end ForestLogic
end

section
namespace ForestLogic
open Finset
open scoped Pointwise

/-- A new set of vertices in a disjoint union amounts to an arbitrary,
independent choice of a subset in each component. -/
inductive Expands {p : ℕ} : List (Piece p) → List (Piece (p+1)) → Prop
  | nil : Expands [] []
  | cons (G : Piece p) (U : Finset (Fin G.vertices)) {L R} :
      Expands L R → Expands (G::L) (marked G U::R)

noncomputable def diagram (q : ℕ) (L : List (Piece p)) : RankType q p :=
  (L.map (typeOf q)).sum

theorem diagram_nil (p q) : diagram q ([] : List (Piece p))=0 := rfl
theorem diagram_cons (q) (G : Piece p) (L : List (Piece p)) :
    diagram q (G::L)=typeOf q G + diagram q L := rfl

def atoms : (q p : ℕ)→RankType q p→Observation p
  | 0,_,v => v
  | _+1,_,v => v.1

theorem diagram_atoms (L : List (Piece p)) (q) :
    atoms q p (diagram q L)=diagram 0 L := by
  induction L with
  | nil => cases q <;> rfl
  | cons G L ih =>
    cases q with
    | zero => rfl
    | succ q =>
      change observe G+(diagram (q+1) L).1=observe G+(show Observation p from diagram 0 L)
      exact congrArg (observe G + ·) ih

theorem diagram_moves (q) (L : List (Piece p)) (v : RankType q (p+1)) :
    v∈(diagram (q+1) L).2 ↔ ∃ R,Expands L R ∧ diagram q R=v := by
  classical
  induction L generalizing v with
  | nil =>
    change v∈(0 : Finset (RankType q (p+1))) ↔ _
    constructor
    · intro h;exact ⟨[],.nil,(by simpa using h : v=0).symm⟩
    · rintro ⟨R,e,rfl⟩;cases e;simp [diagram]
  | cons G L ih =>
    change v∈(univ.image (fun U : Finset (Fin G.vertices) => typeOf q (marked G U)))+(diagram (q+1) L).2 ↔ _
    rw [Finset.mem_add]
    constructor
    · rintro ⟨w,hw,z,hz,rfl⟩
      obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨R,e,rfl⟩ := (ih _).mp hz
      exact ⟨_,.cons _ _ e,rfl⟩
    · rintro ⟨R,e,rfl⟩
      cases e with
      | cons _ U tail =>
        exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ U),_,(ih _).mpr ⟨_,tail,rfl⟩,rfl⟩

/-- Monadic second-order formulas with p free sets and quantifier rank at
most q. A first-order variable is a set of size one. Subset and adjacency
are read from the outside and adjacent tests. -/
inductive Formula : ℕ→ℕ→Type
  | atom {q p} (t : Test p) (value : Cut) : Formula q p
  | neg {q p} : Formula q p→Formula q p
  | conj {q p} : Formula q p→Formula q p→Formula q p
  | existsSet {q p} : Formula q (p+1)→Formula (q+1) p

/-- Semantics on the actual disjoint union of the pieces. Atomic counts
are summed between components, and a set quantifier ranges over every
choice of vertex subsets in its components. -/
def Holds : {q p : ℕ}→Formula q p→List (Piece p)→Prop
  | _,_,.atom t value,L => diagram 0 L t=value
  | _,_,.neg f,L => ¬Holds f L
  | _,_,.conj f g,L => Holds f L ∧ Holds g L
  | _,_,.existsSet f,L => ∃ R,Expands L R ∧ Holds f R

def Reads : {q p : ℕ}→Formula q p→RankType q p→Prop
  | q,p,.atom t value,v => atoms q p v t=value
  | _,_,.neg f,v => ¬Reads f v
  | _,_,.conj f g,v => Reads f v ∧ Reads g v
  | _,_,.existsSet f,v => ∃ w∈v.2,Reads f w

theorem semantics (f : Formula q p) (L : List (Piece p)) : Holds f L ↔ Reads f (diagram q L) := by
  induction f with
  | atom t value => simp only [Holds,Reads,diagram_atoms]
  | neg f ih => exact not_congr (ih L)
  | conj f g hf hg => exact and_congr (hf L) (hg L)
  | @existsSet q p f ih =>
    constructor
    · rintro ⟨R,e,h⟩
      exact ⟨_,(diagram_moves q L _).mpr ⟨R,e,rfl⟩,(ih R).mp h⟩
    · rintro ⟨w,h,hf⟩
      obtain ⟨R,e,rfl⟩ := (diagram_moves q L _).mp h
      exact ⟨_,e,(ih R).mpr hf⟩

theorem histogram {M : Type*} [AddCommMonoid M] [Fintype M] [DecidableEq M] (L : List M) :
    evaluate (fun a => L.count a)=L.sum := by
  induction L with
  | nil => simp [evaluate]
  | cons a L ih =>
    have e : (fun x => (a::L).count x)=bump (fun x => L.count x) a := by
      funext x;by_cases h : x=a
      · subst x;simp [bump]
      · simp [bump,h,List.count_cons,beq_iff_eq,Ne.symm h]
    rw [e,eval_bump,ih,List.sum_cons,add_comm]

theorem cap_nsmul {M : Type*} [AddCommMonoid M] [Fintype M] [DecidableEq M] {k : ℕ} (st : Stable M k)
    (n : ℕ) (x : M) : min k n • x=n • x := by
  rcases le_total n k with l|l
  · rw [min_eq_right l]
  · rw [min_eq_left l]
    induction n,l using Nat.le_induction with
    | base => rfl
    | succ m le ih => exact ih.trans (stable_above st le x)

/-- Equal counts of connected rank types up to the explicit threshold
give identical truth values for every rank-q MSO formula. -/
theorem component_composition (q p : ℕ) (L R : List (Piece p))
    (counts : ∀ a : RankType q p,
      min (threshold q p) ((L.map (typeOf q)).count a) =
      min (threshold q p) ((R.map (typeOf q)).count a)) (f : Formula q p) : Holds f L ↔ Holds f R := by
  rw [semantics,semantics]
  have equal : diagram q L=diagram q R := by
    unfold diagram;rw [←histogram,←histogram]
    apply Finset.sum_congr rfl
    intro a _
    rw [←cap_nsmul (stable_types q p) _ a,counts a,cap_nsmul]
    exact stable_types q p
  rw [equal]

end ForestLogic
end

section
namespace StandardForestLogic
open Finset ForestLogic
open scoped Pointwise

/-- The atomic diagram of a graph with named vertices and unary predicates.
A vertex name can be absent in one summand of a disjoint union. -/
inductive Test (v s : ℕ)
  | present : Fin v→Test v s
  | equal : Fin v→Fin v→Test v s
  | adjacent : Fin v→Fin v→Test v s
  | member : Fin v→Fin s→Test v s
deriving DecidableEq

instance (v s : ℕ) : Fintype (Test v s) where
  elems := (univ.image Test.present) ∪ ((univ : Finset (Fin v×Fin v)).image (fun z => Test.equal z.1 z.2)) ∪
    ((univ : Finset (Fin v×Fin v)).image (fun z => Test.adjacent z.1 z.2)) ∪
    ((univ : Finset (Fin v×Fin s)).image (fun z => Test.member z.1 z.2))
  complete t := by cases t <;> simp

abbrev Observation (v s : ℕ) := Test v s→Cut

structure Piece (v s : ℕ) where
  vertices : ℕ
  edge : Fin vertices→Fin vertices→Prop
  point : Fin v→Option (Fin vertices)
  mark : Fin s→Fin vertices→Prop

def Truth (G : Piece v s) : Test v s→Prop
  | .present i => ∃ x,G.point i=some x
  | .equal i j => ∃ x,G.point i=some x ∧ G.point j=some x
  | .adjacent i j => ∃ x y,G.point i=some x ∧ G.point j=some y ∧ G.edge x y
  | .member i j => ∃ x,G.point i=some x ∧ G.mark j x

noncomputable def observe (G : Piece v s) : Observation v s := by
  classical exact fun t => if Truth G t then Cut.many else Cut.empty

def newPoint (G : Piece v s) (x : Option (Fin G.vertices)) : Piece (v+1) s where
  vertices := G.vertices
  edge := G.edge
  point := Fin.cases x G.point
  mark := G.mark

def newSet (G : Piece v s) (U : Finset (Fin G.vertices)) : Piece v (s+1) where
  vertices := G.vertices
  edge := G.edge
  point := G.point
  mark := Fin.cases (·∈U) G.mark

def tag {α : Type*} : Option α→Cut | none => .empty | some _ => .one

/-- Rank is the number of nested ordinary MSO quantifiers. Each successor
records set moves separately from single-point moves. The empty local
point move leaves the new constant undefined. This is the local view when
another component supplies the named vertex. -/
def RankType : ℕ→ℕ→ℕ→Type
  | 0,v,s => Observation v s
  | q+1,v,s => Observation v s × Finset (RankType q (v+1) s × Cut) × Finset (RankType q v (s+1))

noncomputable instance rankDec (q v s : ℕ) : DecidableEq (RankType q v s) := Classical.decEq _
noncomputable instance rankFinite : ∀ q v s,Fintype (RankType q v s)
  | 0,v,s => inferInstanceAs (Fintype (Observation v s))
  | q+1,v,s =>
    letI := rankFinite q (v+1) s
    letI := rankFinite q v (s+1)
    inferInstanceAs (Fintype (Observation v s × Finset (RankType q (v+1) s × Cut) × Finset (RankType q v (s+1))))

noncomputable instance rankAdd : ∀ q v s,AddCommMonoid (RankType q v s)
  | 0,v,s => inferInstanceAs (AddCommMonoid (Observation v s))
  | q+1,v,s =>
    letI := rankAdd q (v+1) s
    letI := rankAdd q v (s+1)
    inferInstanceAs (AddCommMonoid (Observation v s × Finset (RankType q (v+1) s × Cut) × Finset (RankType q v (s+1))))

noncomputable def typeOf : (q : ℕ)→{v s : ℕ}→Piece v s→RankType q v s
  | 0,_,_,G => observe G
  | q+1,_,_,G => (observe G,univ.image (fun x => (typeOf q (newPoint G x),tag x)),
      univ.image (fun U => typeOf q (newSet G U)))

theorem stable_cut : Stable Cut 2 := by intro x;cases x <;> rfl
theorem stable_observations (v s : ℕ) : Stable (Observation v s) 2 := by
  intro x;funext t;change 2 • x t=3 • x t;exact stable_cut (x t)

noncomputable def threshold : ℕ→ℕ→ℕ→ℕ
  | 0,_,_ => 2
  | q+1,v,s => max 2 (max (Fintype.card (RankType q (v+1) s × Cut)*max (threshold q (v+1) s) 2+1)
      (Fintype.card (RankType q v (s+1))*threshold q v (s+1)+1))

theorem stable_types : ∀ q v s,Stable (RankType q v s) (threshold q v s)
  | 0,v,s => stable_observations v s
  | q+1,v,s => by
    have pair : Stable (RankType q (v+1) s × Cut) (max (threshold q (v+1) s) 2) := by
      intro y;apply Prod.ext
      · exact stable_above (stable_types q (v+1) s) (le_max_left ..) y.1
      · exact stable_above stable_cut (le_max_right ..) y.2
    intro x
    apply Prod.ext
    · exact stable_above (stable_observations v s) (Nat.le_max_left ..) x.1
    · apply Prod.ext
      · exact stable_above (powerset_stable pair) ((le_max_left ..).trans (le_max_right ..)) x.2.1
      · exact stable_above (powerset_stable (stable_types q v (s+1))) ((le_max_right ..).trans (le_max_right ..)) x.2.2

end StandardForestLogic
end

section
namespace StandardForestLogic
open Finset
open scoped Pointwise

inductive MarkSet {v s : ℕ} : List (Piece v s)→List (Piece v (s+1))→Prop
  | nil : MarkSet [] []
  | cons (G : Piece v s) (U : Finset (Fin G.vertices)) {L R} :
      MarkSet L R→MarkSet (G::L) (newSet G U::R)

inductive MarkPoint {v s : ℕ} : List (Piece v s)→List (Piece (v+1) s)→ForestLogic.Cut→Prop
  | nil : MarkPoint [] [] 0
  | cons (G : Piece v s) (u : Option (Fin G.vertices)) {L R k} :
      MarkPoint L R k→MarkPoint (G::L) (newPoint G u::R) (tag u+k)

noncomputable def diagram (q : ℕ) (L : List (Piece v s)) : RankType q v s := (L.map (typeOf q)).sum

def atoms : (q v s : ℕ)→RankType q v s→Observation v s
  | 0,_,_,t => t
  | _+1,_,_,t => t.1

theorem diagram_atoms (L : List (Piece v s)) (q) : atoms q v s (diagram q L)=diagram 0 L := by
  induction L with
  | nil => cases q <;> rfl
  | cons G L ih =>
    cases q with
    | zero => rfl
    | succ q =>
      change observe G+(diagram (q+1) L).1=observe G+(show Observation v s from diagram 0 L)
      exact congrArg (observe G + ·) ih

theorem set_moves (q) (L : List (Piece v s)) (t : RankType q v (s+1)) :
    t∈(diagram (q+1) L).2.2 ↔ ∃ R,MarkSet L R ∧ diagram q R=t := by
  classical
  induction L generalizing t with
  | nil =>
    change t∈(0 : Finset (RankType q v (s+1))) ↔ _
    constructor
    · intro h;exact ⟨[],.nil,(by simpa using h : t=0).symm⟩
    · rintro ⟨R,e,rfl⟩;cases e;simp [diagram]
  | cons G L ih =>
    change t∈(univ.image (fun U : Finset (Fin G.vertices) => typeOf q (newSet G U)))+(diagram (q+1) L).2.2 ↔ _
    rw [Finset.mem_add]
    constructor
    · rintro ⟨w,hw,z,hz,rfl⟩
      obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨R,e,rfl⟩ := (ih _).mp hz
      exact ⟨_,.cons _ _ e,rfl⟩
    · rintro ⟨R,e,rfl⟩;cases e with
      | cons _ U tail => exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ U),_,(ih _).mpr ⟨_,tail,rfl⟩,rfl⟩

theorem point_moves (q) (L : List (Piece v s)) (t : RankType q (v+1) s) (k : ForestLogic.Cut) :
    (t,k)∈(diagram (q+1) L).2.1 ↔ ∃ R,MarkPoint L R k ∧ diagram q R=t := by
  classical
  induction L generalizing t k with
  | nil =>
    change (t,k)∈(0 : Finset (RankType q (v+1) s×ForestLogic.Cut)) ↔ _
    constructor
    · intro h;have e : (t,k)=0 := by simpa using h
      have h₁ := congrArg Prod.fst e;have h₂ := congrArg Prod.snd e
      change k=0 at h₂
      exact ⟨[],h₂ ▸ .nil,h₁.symm⟩
    · rintro ⟨R,e,rfl⟩;cases e;simp [diagram]
  | cons G L ih =>
    change (t,k)∈(univ.image (fun x : Option (Fin G.vertices) => (typeOf q (newPoint G x),tag x)))+(diagram (q+1) L).2.1 ↔ _
    rw [Finset.mem_add]
    constructor
    · rintro ⟨w,hw,⟨z,b⟩,hz,eq⟩
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨R,e,rfl⟩ := (ih _ _).mp hz
      have tagEq : tag x+b=k := congrArg Prod.snd eq
      refine ⟨newPoint G x::R,?_,congrArg Prod.fst eq⟩
      rw [←tagEq];exact MarkPoint.cons _ _ e
    · rintro ⟨R,e,rfl⟩;cases e with
      | cons _ x tail => exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ x),_,(ih _ _).mpr ⟨_,tail,rfl⟩,rfl⟩

/-- The usual two-sorted MSO syntax. Both first-order and set quantifiers
increase rank by one. The presence test describes partial local assignments
in a summand and is always satisfied for a globally bound first-order name. -/
inductive Formula : ℕ→ℕ→ℕ→Type
  | atom {q v s} : Test v s→Formula q v s
  | neg {q v s} : Formula q v s→Formula q v s
  | conj {q v s} : Formula q v s→Formula q v s→Formula q v s
  | existsPoint {q v s} : Formula q (v+1) s→Formula (q+1) v s
  | existsSet {q v s} : Formula q v (s+1)→Formula (q+1) v s

def Holds : {q v s : ℕ}→Formula q v s→List (Piece v s)→Prop
  | _,_,_,.atom t,L => diagram 0 L t≠0
  | _,_,_,.neg f,L => ¬Holds f L
  | _,_,_,.conj f g,L => Holds f L ∧ Holds g L
  | _,_,_,.existsPoint f,L => ∃ R,MarkPoint L R .one ∧ Holds f R
  | _,_,_,.existsSet f,L => ∃ R,MarkSet L R ∧ Holds f R

def Reads : {q v s : ℕ}→Formula q v s→RankType q v s→Prop
  | q,v,s,.atom t,e => atoms q v s e t≠0
  | _,_,_,.neg f,e => ¬Reads f e
  | _,_,_,.conj f g,e => Reads f e ∧ Reads g e
  | _,_,_,.existsPoint f,e => ∃ t,(t,ForestLogic.Cut.one)∈e.2.1 ∧ Reads f t
  | _,_,_,.existsSet f,e => ∃ t∈e.2.2,Reads f t

theorem semantics (f : Formula q v s) (L : List (Piece v s)) : Holds f L ↔ Reads f (diagram q L) := by
  induction f with
  | atom t => simp only [Reads,Holds,diagram_atoms]
  | neg f ih => exact not_congr (ih L)
  | conj f g hf hg => exact and_congr (hf L) (hg L)
  | @existsPoint q v s f ih =>
    constructor
    · rintro ⟨R,e,ok⟩;exact ⟨_,(point_moves q L _ _).mpr ⟨R,e,rfl⟩,(ih R).mp ok⟩
    · rintro ⟨t,h,ok⟩;obtain ⟨R,e,rfl⟩ := (point_moves q L _ _).mp h;exact ⟨_,e,(ih R).mpr ok⟩
  | @existsSet q v s f ih =>
    constructor
    · rintro ⟨R,e,ok⟩;exact ⟨_,(set_moves q L _).mpr ⟨R,e,rfl⟩,(ih R).mp ok⟩
    · rintro ⟨t,h,ok⟩;obtain ⟨R,e,rfl⟩ := (set_moves q L _).mp h;exact ⟨_,e,(ih R).mpr ok⟩

end StandardForestLogic
end

section
namespace StandardForestLogic
open Finset

def BackForth {A B : Type*} (r : A→B→Prop) :=
  (∀ a,∃ b,r a b) ∧ (∀ b,∃ a,r a b)

theorem back_mono {A B : Type*} {r s : A→B→Prop} (h : BackForth r) (f : ∀ a b,r a b→s a b) : BackForth s :=
  ⟨fun a => (h.1 a).imp (fun b => f a b),fun b => (h.2 b).imp (fun a => f a b)⟩

/-- The q-round ordinary MSO back-and-forth game with partial free-point
assignments. The players choose actual vertices or arbitrary vertex sets. -/
def Game : (q : ℕ)→{v s : ℕ}→Piece v s→Piece v s→Prop
  | 0,_,_,G,H => observe G=observe H
  | q+1,_,_,G,H => observe G=observe H ∧
      BackForth (fun x y => Game q (newPoint G (some x)) (newPoint H (some y))) ∧
      BackForth (fun X Y => Game q (newSet G X) (newSet H Y))

theorem game_weaken : ∀ q {v s} {G H : Piece v s},Game (q+1) G H→Game q G H
  | 0,_,_,_,_,h => h.1
  | q+1,_,_,_,_,h => ⟨h.1,back_mono h.2.1 (fun _ _ => game_weaken q),back_mono h.2.2 (fun _ _ => game_weaken q)⟩

def reindex (G : Piece v s) (m : Fin w→Option (Fin v)) : Piece w s where
  vertices := G.vertices
  edge := G.edge
  point i := (m i).bind G.point
  mark := G.mark

def extend (m : Fin w→Option (Fin v)) : Fin (w+1)→Option (Fin (v+1)) :=
  Fin.cases (some 0) (fun i => (m i).map Fin.succ)

theorem reindex_point (G : Piece v s) (m : Fin w→Option (Fin v)) (x : Option (Fin G.vertices)) :
    reindex (newPoint G x) (extend m)=newPoint (reindex G m) x := by
  unfold reindex newPoint;congr 1;funext i;refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · cases e : m j <;> simp [extend,e]

theorem reindex_set (G : Piece v s) (m : Fin w→Option (Fin v)) (X : Finset (Fin G.vertices)) :
    reindex (newSet G X) m=newSet (reindex G m) X := rfl

theorem reindex_observe {G H : Piece v s} (eq : observe G=observe H) (m : Fin w→Option (Fin v)) :
    observe (reindex G m)=observe (reindex H m) := by
  classical
  have atomic (t : Test v s) : Truth G t ↔ Truth H t := by
    have e := congrFun eq t
    by_cases g : Truth G t <;> by_cases h : Truth H t <;> simp_all [observe]
  funext t;apply congrArg (fun P : Prop => if P then ForestLogic.Cut.many else .empty);apply propext
  cases t with
  | present i =>
    cases a : m i with
    | none => simp [Truth,reindex,a]
    | some i' => simpa [Truth,reindex,a] using atomic (.present i')
  | equal i j =>
    cases a : m i <;> cases b : m j <;> simp [Truth,reindex,a,b]
    exact atomic (.equal _ _)
  | adjacent i j =>
    cases a : m i <;> cases b : m j <;> simp [Truth,reindex,a,b]
    simpa [Truth] using atomic (.adjacent _ _)
  | member i j =>
    cases a : m i with
    | none => simp [Truth,reindex,a]
    | some i' => simpa [Truth,reindex,a] using atomic (.member i' j)

theorem game_reindex : ∀ q {v s} {G H : Piece v s},Game q G H→
    ∀ {w} (m : Fin w→Option (Fin v)),Game q (reindex G m) (reindex H m)
  | 0,_,_,_,_,h,_,m => reindex_observe h m
  | q+1,_,_,G,H,h,_,m => by
    refine ⟨reindex_observe h.1 m,back_mono h.2.1 (fun x y ok => ?_),back_mono h.2.2 (fun X Y ok => ?_)⟩
    · change Fin G.vertices at x
      change Fin H.vertices at y
      erw [←reindex_point G m (some x),←reindex_point H m (some y)]
      exact game_reindex q ok (extend m)
    · exact game_reindex q ok m

theorem absent_move {G H : Piece v s} (h : Game q G H) : Game q (newPoint G none) (newPoint H none) := by
  let m : Fin (v+1)→Option (Fin v) := Fin.cases none some
  have eq (K : Piece v s) : reindex K m=newPoint K none := by
    unfold newPoint reindex;congr 1;funext i;exact Fin.cases rfl (fun _ => rfl) i
  simpa only [eq] using game_reindex q h m

theorem image_game {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Z] (f : X→Z) (g : Y→Z) :
    univ.image f=univ.image g ↔ BackForth (fun x y => f x=g y) := by
  constructor
  · intro h;constructor
    · intro a;have m := mem_image_of_mem f (mem_univ a)
      rw [h] at m;obtain ⟨b,_,e⟩ := mem_image.mp m;exact ⟨b,e.symm⟩
    · intro b;have m := mem_image_of_mem g (mem_univ b)
      rw [←h] at m;obtain ⟨a,_,e⟩ := mem_image.mp m;exact ⟨a,e⟩
  · intro h;ext z;constructor
    · intro m;obtain ⟨a,_,rfl⟩ := mem_image.mp m;obtain ⟨b,e⟩ := h.1 a;exact mem_image.mpr ⟨b,mem_univ _,e.symm⟩
    · intro m;obtain ⟨b,_,rfl⟩ := mem_image.mp m;obtain ⟨a,e⟩ := h.2 b;exact mem_image.mpr ⟨a,mem_univ _,e⟩

theorem component_type_iff_game : ∀ q {v s} (G H : Piece v s),typeOf q G=typeOf q H ↔ Game q G H
  | 0,_,_,_,_ => Iff.rfl
  | q+1,v,s,G,H => by
    change (_,_,_) = (_,_,_) ↔ _
    simp only [Prod.mk.injEq,image_game]
    constructor
    · rintro ⟨base,pt,st⟩
      refine ⟨base,⟨fun x => ?_,fun y => ?_⟩,back_mono st (fun x y => (component_type_iff_game q _ _).mp)⟩
      · obtain ⟨y,e⟩ := pt.1 (some x)
        cases y with
        | none => exact (nomatch e.2)
        | some y => exact ⟨y,(component_type_iff_game q _ _).mp e.1⟩
      · obtain ⟨x,e⟩ := pt.2 (some y)
        cases x with
        | none => exact (nomatch e.2)
        | some x => exact ⟨x,(component_type_iff_game q _ _).mp e.1⟩
    · intro game
      have nil := (component_type_iff_game q _ _).mpr (absent_move (game_weaken q game))
      refine ⟨game.1,⟨fun x => ?_,fun y => ?_⟩,back_mono game.2.2 (fun _ _ => (component_type_iff_game q _ _).mpr)⟩
      · cases x with
        | none => exact ⟨none,And.intro nil rfl⟩
        | some x => obtain ⟨y,ok⟩ := game.2.1.1 x;exact ⟨some y,And.intro ((component_type_iff_game q _ _).mpr ok) rfl⟩
      · cases y with
        | none => exact ⟨none,And.intro nil rfl⟩
        | some y => obtain ⟨x,ok⟩ := game.2.1.2 y;exact ⟨some x,And.intro ((component_type_iff_game q _ _).mpr ok) rfl⟩

end StandardForestLogic
end

section
namespace LabelledAssembly
open Filter Finset
open scoped Topology

structure Smooth (a : ℕ→ℝ) (ρ : ℝ) : Prop where
  nonnegative : ∀ n,0 ≤ a n
  positive : ∀ᶠ n in atTop,0<a n
  radius_pos : 0<ρ
  ratios : Tendsto (fun n => a n/a (n+1)) atTop (𝓝 ρ)

noncomputable def shifted (a : ℕ→ℝ) (n j : ℕ) := if j ≤ n then a (n-j)/a n else 0

theorem shifted_tendsto {a : ℕ→ℝ} {ρ} (h : Smooth a ρ) (j : ℕ) :
    Tendsto (fun n => shifted a n j) atTop (𝓝 (ρ^j)) := by
  have step (k : ℕ) : Tendsto (fun n => a n/a (n+k)) atTop (𝓝 (ρ^k)) := by
    induction k with
    | zero =>
      simp only [Nat.add_zero,pow_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [h.positive] with n hn using (div_self (ne_of_gt hn)).symm
    | succ k ih =>
      rw [pow_succ]
      have ratio := h.ratios.comp (tendsto_add_atTop_nat k)
      apply (ih.mul ratio).congr'
      filter_upwards [(tendsto_add_atTop_nat k).eventually h.positive] with n hn
      change a n/a (n+k)*(a (n+k)/a (n+k+1))=a n/a (n+k+1)
      exact div_mul_div_cancel₀ (ne_of_gt hn)
  apply (tendsto_add_atTop_iff_nat j).mp
  simpa [shifted] using step j

theorem uniform_shift_bound {a : ℕ→ℝ} {ρ s} (h : Smooth a ρ) (hs : ρ<s) :
    ∃ B,0 ≤ B ∧ ∀ᶠ n in atTop,∀ j,shifted a n j ≤ B*s^j := by
  have pos : 0<s := h.radius_pos.trans hs
  obtain ⟨N,good⟩ := eventually_atTop.mp (h.positive.and (h.ratios.eventually_lt_const hs))
  let b (i : ℕ) := a i*s^i
  have bn (i) : 0 ≤ b i := mul_nonneg (h.nonnegative i) (pow_nonneg pos.le _)
  have bpos : 0<b N := mul_pos (good N le_rfl).1 (pow_pos pos _)
  have mono {i j : ℕ} (hi : N ≤ i) (ij : i ≤ j) : b i ≤ b j := by
    induction j,ij using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have left := (div_lt_iff₀ (good (j+1) (by omega)).1).mp (good j (by omega)).2
      exact ih.trans (by dsimp [b];rw [pow_succ];nlinarith [mul_le_mul_of_nonneg_right left.le (pow_nonneg pos.le j)])
  let initial := ∑ i∈range (N+1),b i
  let B := 1+initial/b N
  have pinit : 0 ≤ initial := Finset.sum_nonneg (fun i _ => bn i)
  have one : 1 ≤ B := by exact le_add_of_nonneg_right (div_nonneg pinit bpos.le)
  refine ⟨B,zero_le_one.trans one,eventually_atTop.mpr ⟨N,fun n hn j => ?_⟩⟩
  by_cases small : j ≤ n
  · rw [shifted,if_pos small,div_le_iff₀ (good n hn).1]
    let i := n-j
    have join : n=i+j := by dsimp [i];omega
    have ib : b i ≤ B*b n := by
      by_cases hi : N ≤ i
      · exact (mono hi (by omega)).trans (le_mul_of_one_le_left (bn n) one)
      · have le : b i ≤ initial := Finset.single_le_sum (f:=b) (fun x _ => bn x) (mem_range.mpr (by omega))
        have u : B*b N=b N+initial := by dsimp [B];field_simp [ne_of_gt bpos]
        exact le.trans ((by linarith : initial ≤ B*b N).trans
          (mul_le_mul_of_nonneg_left (mono le_rfl hn) (zero_le_one.trans one)))
    change a i ≤ B*s^j*a n
    apply (le_of_mul_le_mul_right (a:=s^i) ?_ (pow_pos pos i))
    change a i*s^i ≤ B*s^j*a n*s^i
    change a i*s^i ≤ B*(a n*s^n) at ib
    convert ib using 1
    rw [join,pow_add];ring
  · rw [shifted,if_neg small];exact mul_nonneg (zero_le_one.trans one) (pow_nonneg pos.le _)

/-- Transfer of an absolutely convergent coefficient multiplier through
a smooth labelled counting sequence. -/
theorem coefficient_limit {a : ℕ→ℝ} {ρ s : ℝ} (h : Smooth a ρ) (hs : ρ<s)
    (b : ℕ→ℝ) (hb : Summable (fun j => |b j| * s^j)) :
    Tendsto (fun n => ∑' j,b j*shifted a n j) atTop (𝓝 (∑' j,b j*ρ^j)) := by
  obtain ⟨B,pos,bnd⟩ := uniform_shift_bound h hs
  apply tendsto_tsum_of_dominated_convergence (hb.mul_left B) (fun j => tendsto_const_nhds.mul (shifted_tendsto h j))
  filter_upwards [bnd] with n hn j
  have ge : 0 ≤ shifted a n j := by
    unfold shifted;split
    · exact div_nonneg (h.nonnegative _) (h.nonnegative _)
    · rfl
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ge]
  calc
    |b j| * shifted a n j  ≤  |b j| * (B*s^j) := mul_le_mul_of_nonneg_left (hn j) (abs_nonneg _)
    _ = _ := by ring

end LabelledAssembly
end

section
namespace LabelledAssembly
open PowerSeries Finset
open scoped PowerSeries Nat

abbrev Series := PowerSeries ℝ

/-- The EGF of unordered labelled sets with component EGF f. -/
noncomputable def sets (f : Series) : Series := (PowerSeries.exp ℝ).subst f

theorem sets_zero (f : Series) (f0 : constantCoeff f=0) : constantCoeff (sets f)=1 := by
  rw [sets,constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero f0,constantCoeff_exp,map_one]

theorem d_sets (f : Series) (f0 : constantCoeff f=0) : d⁄dX (sets f)=sets f*d⁄dX f := by
  rw [sets,derivative_subst (.of_constantCoeff_zero' f0),derivative_exp]

theorem constant_one {f : Series} (der : d⁄dX f=0) (c : constantCoeff f=1) : f=1 := by
  ext n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using c
  | succ n =>
    have h := congrArg (coeff n) der
    rw [coeff_derivative,map_zero] at h
    have nz : (n:ℝ)+1≠0 := by positivity
    simpa using (mul_eq_zero.mp h).resolve_right nz

theorem sets_inverse {f : Series} (f0 : constantCoeff f=0) : sets f*sets (-f)=1 := by
  have neg0 : constantCoeff (-f)=0 := by simp [f0]
  apply constant_one
  · simp only [Derivation.leibniz,d_sets _ f0,d_sets _ neg0,map_neg,smul_eq_mul]
    ring
  · rw [map_mul,sets_zero _ f0,sets_zero _ neg0,mul_one]

theorem sets_add {f g : Series} (f0 : constantCoeff f=0) (g0 : constantCoeff g=0) :
    sets (f+g)=sets f*sets g := by
  have sum0 : constantCoeff (f+g)=0 := by simp [f0,g0]
  have inv0 : constantCoeff (-(f+g))=0 := by rw [map_neg,sum0,neg_zero]
  have unity : sets f*sets g*sets (-(f+g))=1 := by
    apply constant_one
    · simp only [Derivation.leibniz,d_sets _ f0,d_sets _ g0,d_sets _ inv0,map_neg,map_add,smul_eq_mul]
      ring
    · rw [map_mul,map_mul,sets_zero _ f0,sets_zero _ g0,sets_zero _ inv0];simp
  have inv := sets_inverse sum0
  calc
    sets (f+g) = sets (f+g)*(sets f*sets g*sets (-(f+g))) := by rw [unity,mul_one]
    _ = sets f*sets g*(sets (f+g)*sets (-(f+g))) := by ring
    _ = _ := by rw [inv,mul_one]

theorem coeff_sets {f : Series} (f0 : constantCoeff f=0) (n) :
    coeff n (sets f)=∑ j∈range (n+1),coeff n (f^j)/(j.factorial : ℝ) := by
  rw [sets,coeff_subst' (.of_constantCoeff_zero' f0)]
  have h (j : ℕ) : coeff j (PowerSeries.exp ℝ) • coeff n (f^j)=coeff n (f^j)/(j.factorial : ℝ) := by
    rw [coeff_exp,smul_eq_mul];simp [div_eq_mul_inv,mul_comm]
  simp_rw [h]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra! bad
  have gt : n<j := by have := (mt Finset.mem_range.mpr bad);omega
  have e : coeff n (f^j)=0 := coeff_of_lt_order _ ((by exact_mod_cast gt : (n:ℕ∞)<j).trans_le
      (le_order_pow_of_constantCoeff_eq_zero _ f0))
  exact hj (by simp [e])

def Positive (f : Series) := ∀ n,0≤coeff n f
def Majorized (f g : Series) := ∀ n,|coeff n f| ≤ coeff n g

theorem positive_mul {f g : Series} (hf : Positive f) (hg : Positive g) : Positive (f*g) := by
  intro n;rw [coeff_mul];exact Finset.sum_nonneg (fun k _ => mul_nonneg (hf _) (hg _))

theorem positive_pow {f : Series} (hf : Positive f) (j : ℕ) : Positive (f^j) := by
  induction j with
  | zero => intro n;simp [coeff_one];split <;> simp_all
  | succ j ih => rw [pow_succ];exact positive_mul ih hf

theorem sets_positive {f : Series} (f0 : constantCoeff f=0) (hf : Positive f) : Positive (sets f) := by
  intro n;rw [coeff_sets f0];exact Finset.sum_nonneg (fun j _ => div_nonneg (positive_pow hf j n) (by positivity))

theorem inverse_majorant {f : Series} (f0 : constantCoeff f=0) (hf : Positive f) :
    Majorized (sets (-f)) (sets f) := by
  have ng : constantCoeff (-f)=0 := by simp [f0]
  intro n;rw [coeff_sets ng,coeff_sets f0]
  calc
    _ ≤ ∑ j∈range (n+1),|coeff n ((-f)^j)/(j.factorial : ℝ)| := Finset.abs_sum_le_sum_abs ..
    _ = _ := by
      apply Finset.sum_congr rfl;intro j _
      rcases Nat.even_or_odd j with e|e
      · rw [e.neg_pow,abs_of_nonneg (div_nonneg (positive_pow hf j n) (by positivity))]
      · rw [e.neg_pow,map_neg,neg_div,abs_neg,abs_of_nonneg (div_nonneg (positive_pow hf j n) (by positivity))]

end LabelledAssembly
end

section
namespace LabelledAssembly
open PowerSeries Finset
open scoped Nat

noncomputable def term (f : Series) (s : ℝ) (n : ℕ) := coeff n f*s^n
def Converges (f : Series) (s : ℝ) := Summable (fun n => ‖term f s n‖)
noncomputable def value (f : Series) (s : ℝ) := ∑' n,term f s n

theorem term_mul (f g : Series) (s : ℝ) (n : ℕ) :
    term (f*g) s n=∑ u∈antidiagonal n,term f s u.1*term g s u.2 := by
  rw [term,coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [←Finset.mem_antidiagonal.mp hu,pow_add]
  unfold term
  ring

theorem conv_mul {f g : Series} {s} (hf : Converges f s) (hg : Converges g s) : Converges (f*g) s := by
  unfold Converges;simp_rw [term_mul]
  exact summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg

theorem value_mul {f g : Series} {s} (hf : Converges f s) (hg : Converges g s) :
    value (f*g) s=value f s*value g s := by
  unfold value;simp_rw [term_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm

theorem term_one (s : ℝ) (n : ℕ) : term 1 s n=if n=0 then 1 else 0 := by
  by_cases e : n=0 <;> simp [term,coeff_one,e]

theorem conv_one (s : ℝ) : Converges 1 s := by
  unfold Converges;simp_rw [term_one];simpa using (summable_of_ne_finset_zero (s:={0}) (fun n hn => by simp_all) : Summable fun n : ℕ => ‖if n=0 then (1:ℝ) else 0‖)

theorem value_one (s : ℝ) : value 1 s=1 := by simp [value,term_one]

theorem conv_pow {f : Series} {s} (hf : Converges f s) (j) : Converges (f^j) s := by
  induction j with
  | zero => simpa using conv_one s
  | succ j ih => rw [pow_succ];exact conv_mul ih hf

theorem value_pow {f : Series} {s} (hf : Converges f s) (j) : value (f^j) s=(value f s)^j := by
  induction j with
  | zero => simp [value_one]
  | succ j ih => rw [pow_succ,pow_succ,value_mul (conv_pow hf j) hf,ih]

theorem conv_of_major {f g : Series} {s} (hs : 0≤s) (bound : Majorized f g) (hg : Converges g s) :
    Converges f s := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
  intro n
  simp only [term,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hs n)]
  exact mul_le_mul_of_nonneg_right ((bound n).trans (le_abs_self _)) (pow_nonneg hs _)

theorem pow_outside {f : Series} (f0 : constantCoeff f=0) {j n : ℕ} (lt : n<j) : coeff n (f^j)=0 := by
  exact coeff_of_lt_order _ ((by exact_mod_cast lt : (n:ℕ∞)<j).trans_le (le_order_pow_of_constantCoeff_eq_zero _ f0))

theorem term_sets {f : Series} (f0 : constantCoeff f=0) (s : ℝ) (n) :
    term (sets f) s n=∑' j,term (f^j) s n/(j.factorial : ℝ) := by
  rw [term,coeff_sets f0,Finset.sum_mul]
  rw [tsum_eq_sum (s:=range (n+1)) (fun j hj => by
    rw [term,pow_outside f0 (by have := (mt Finset.mem_range.mpr hj);omega),zero_mul,zero_div])]
  apply Finset.sum_congr rfl
  intro j _;unfold term;ring

theorem exponential_series {f : Series} {s} (hs : 0≤s) (f0 : constantCoeff f=0) (hf : Positive f)
    (hc : Converges f s) : Converges (sets f) s ∧ value (sets f) s=Real.exp (value f s) := by
  let data (z : ℕ×ℕ) := term (f^z.1) s z.2/(z.1.factorial : ℝ)
  have nn (z : ℕ×ℕ) : 0≤data z := div_nonneg (mul_nonneg (positive_pow hf _ _) (pow_nonneg hs _)) (by positivity)
  have sumrow (j : ℕ) : ∑' n,data (j,n)=(value f s)^j/(j.factorial : ℝ) := by
    simp only [data,tsum_div_const];rw [←value_pow hc j];rfl
  have full : Summable data := by
    apply (summable_prod_of_nonneg nn).mpr
    constructor
    · intro j
      change Summable (fun n => term (f^j) s n/(j.factorial:ℝ))
      have hj : Summable (fun n => ‖term (f^j) s n‖) := conv_pow hc j
      exact hj.of_norm.div_const (j.factorial:ℝ)
    · simp_rw [sumrow];exact Real.summable_pow_div_factorial _
  have swapped : Summable (fun z : ℕ×ℕ => data (z.2,z.1)) := full.prod_symm
  obtain ⟨_,outer⟩ := (summable_prod_of_nonneg (fun z => nn (z.2,z.1))).mp swapped
  have col (n) : term (sets f) s n=∑' j,data (j,n) := term_sets f0 s n
  have sgn (n) : ‖term (sets f) s n‖=term (sets f) s n := Real.norm_of_nonneg (mul_nonneg (sets_positive f0 hf _) (pow_nonneg hs _))
  constructor
  · unfold Converges;simp_rw [sgn,col];exact outer
  · unfold value;simp_rw [col]
    rw [Summable.tsum_comm (f:=fun j n => data (j,n)) full]
    simp_rw [sumrow]
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div];rfl

theorem inverse_value {f : Series} {s} (hs : 0≤s) (f0 : constantCoeff f=0) (hf : Positive f)
    (hc : Converges f s) : Converges (sets (-f)) s ∧ value (sets (-f)) s=Real.exp (-value f s) := by
  obtain ⟨he,exp⟩ := exponential_series hs f0 hf hc
  have hi := conv_of_major hs (inverse_majorant f0 hf) he
  refine ⟨hi,?_⟩
  have prod := value_mul he hi
  rw [sets_inverse f0,value_one,exp] at prod
  rw [Real.exp_neg,←one_div];apply (eq_div_iff (Real.exp_ne_zero _)).mpr
  simpa [mul_comm] using prod.symm

end LabelledAssembly
end

section
namespace LabelledAssembly
open PowerSeries Finset
open scoped Nat

/-- Exactly j components from a connected class. -/
noncomputable def exactCount (f : Series) (j : ℕ) : Series := C (1/(j.factorial : ℝ))*f^j
/-- Fewer than k components from a connected class. -/
noncomputable def low (f : Series) (k : ℕ) : Series := ∑ j∈range k,exactCount f j

def BoundedBy (f g : Series) := ∀ n,coeff n f≤coeff n g

theorem coeff_exact (f : Series) (j n : ℕ) : coeff n (exactCount f j)=coeff n (f^j)/(j.factorial : ℝ) := by
  rw [exactCount,coeff_C_mul];ring

theorem exact_positive {f : Series} (hf : Positive f) (j) : Positive (exactCount f j) := by
  intro n;rw [coeff_exact];exact div_nonneg (positive_pow hf j n) (by positivity)

theorem low_positive {f : Series} (hf : Positive f) (k) : Positive (low f k) := by
  intro n;rw [low,map_sum];exact Finset.sum_nonneg (fun j _ => exact_positive hf j n)

theorem low_le_sets {f : Series} (f0 : constantCoeff f=0) (hf : Positive f) (k : ℕ) : BoundedBy (low f k) (sets f) := by
  intro n;rw [low,map_sum,coeff_sets f0]
  simp_rw [coeff_exact]
  by_cases le : k≤n+1
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
      (fun j _ _ => div_nonneg (positive_pow hf j n) (by positivity))
  · exact le_of_eq (Finset.sum_subset (Finset.range_mono (by omega : n+1≤k)) (fun j _ lt => by
      have gt : n<j := by have := (mt Finset.mem_range.mpr lt);omega
      have e : coeff n (f^j)=0 := coeff_of_lt_order _ ((by exact_mod_cast gt : (n:ℕ∞)<j).trans_le
        (le_order_pow_of_constantCoeff_eq_zero _ f0))
      simp [e])).symm

theorem bounded_mul {a b c d : Series} (ha : Positive a) (hc : Positive c)
    (ab : BoundedBy a b) (cd : BoundedBy c d) : BoundedBy (a*c) (b*d) := by
  intro n;rw [coeff_mul,coeff_mul]
  exact Finset.sum_le_sum (fun u _ => mul_le_mul (ab _) (cd _) (hc _) ((ha _).trans (ab _)))

theorem positive_one : Positive (1 : Series) := by simpa using positive_pow (f:=0) (by intro n;simp) 0

theorem positive_prod {I : Type*} (s : Finset I) (F : I→Series) (pos : ∀ i∈s,Positive (F i)) : Positive (∏ i∈s,F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using positive_one
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx];exact positive_mul (pos x (mem_insert_self ..))
      (ih (fun i hi => pos i (mem_insert_of_mem hi)))

theorem bounded_prod {I : Type*} (s : Finset I) (F G : I→Series) (pos : ∀ i∈s,Positive (F i))
    (bd : ∀ i∈s,BoundedBy (F i) (G i)) : BoundedBy (∏ i∈s,F i) (∏ i∈s,G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n;simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.prod_insert hx]
    have ps (i) (hi : i∈s) := pos i (mem_insert_of_mem hi)
    exact bounded_mul (pos x (mem_insert_self ..)) (positive_prod s F ps) (bd x (mem_insert_self ..))
      (ih ps fun i hi => bd i (mem_insert_of_mem hi))

theorem exact_add (f g : Series) (j : ℕ) :
    exactCount (f+g) j=∑ u∈antidiagonal j,exactCount f u.1*exactCount g u.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => exactCount f a*exactCount g b),exactCount,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i hi
  have le : i≤j := by have := mem_range.mp hi;omega
  have fac : (j.choose i : ℝ)*(i.factorial : ℝ)*((j-i).factorial : ℝ)=(j.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have r : (1/(j.factorial : ℝ))*(j.choose i : ℝ)=1/(i.factorial : ℝ)*(1/((j-i).factorial : ℝ)) := by
    field_simp;linarith
  have lift := congrArg (C (R:=ℝ)) r
  simp only [map_mul,map_natCast] at lift
  simp only [exactCount]
  linear_combination (f^i*g^(j-i))*lift

theorem low_split_bound {f g : Series} (g0 : constantCoeff g=0) (pf : Positive f) (pg : Positive g) (k) :
    BoundedBy (low (f+g) k) (low f k*sets g) := by
  intro n
  -- Group by the number of selected f-components. For a fixed a the
  -- g-component count ranges from zero to k-a-1.
  simp only [low,Finset.sum_mul,map_sum]
  simp_rw [exact_add,map_sum]
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_diag_flip k (fun a b => coeff n (exactCount f a*exactCount g b))]
  apply Finset.sum_le_sum;intro a ha
  have same : (∑ b∈range (k-a),coeff n (exactCount f a*exactCount g b)) =
      coeff n (exactCount f a*low g (k-a)) := by simp [low,Finset.mul_sum]
  rw [same]
  exact bounded_mul (exact_positive pf _) (low_positive pg _) (fun _ => le_rfl) (low_le_sets g0 pg _) n

end LabelledAssembly
end

section
namespace LabelledAssembly
open PowerSeries Finset

structure Components (I : Type*) where
  connected : I→Series
  empty : ∀ i,constantCoeff (connected i)=0
  counts : ∀ i,Positive (connected i)

variable {I : Type*} [Fintype I] [DecidableEq I] (D : Components I)

noncomputable def allObjects : Series := ∏ i,sets (D.connected i)
noncomputable def restriction (f : Series) : Option ℕ→Series
  | none => sets f
  | some k => low f k

end LabelledAssembly
end

section
namespace LabelledAssembly
open Filter Finset PowerSeries
open scoped Nat Topology

theorem conv_smaller {f : Series} {r s : ℝ} (hr : 0≤r) (le : r≤s) (h : Converges f s) : Converges f r := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
  intro n;simp only [term,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr _),abs_of_nonneg (pow_nonneg (hr.trans le) _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr le _) (abs_nonneg _)

theorem conv_scale {f : Series} {s : ℝ} (h : Converges f s) (a : ℝ) : Converges (C a*f) s := by
  apply (h.mul_left ‖a‖).congr
  intro n;simp only [term,coeff_C_mul,mul_assoc,norm_mul]

theorem value_scale (f : Series) (s a : ℝ) : value (C a*f) s=a*value f s := by
  unfold value;rw [←tsum_mul_left];apply tsum_congr;intro n;simp [term,coeff_C_mul,mul_assoc]

theorem conv_add {f g : Series} {s : ℝ} (hf : Converges f s) (hg : Converges g s) : Converges (f+g) s := by
  apply (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) _
  intro n;simp only [term,map_add,add_mul];exact norm_add_le .. 

theorem value_add {f g : Series} {s : ℝ} (hf : Converges f s) (hg : Converges g s) :
    value (f+g) s=value f s+value g s := by
  unfold value;simp only [term,map_add,add_mul];exact hf.of_norm.tsum_add hg.of_norm

noncomputable def partialExp (x : ℝ) (k : ℕ) := ∑ j∈range k,x^j/(j.factorial:ℝ)

theorem low_conv_value {f : Series} {s : ℝ} (h : Converges f s) (k) :
    Converges (low f k) s ∧ value (low f k) s=partialExp (value f s) k := by
  induction k with
  | zero =>
    have e (n) : term 0 s n=0 := by simp [term]
    simp [low,Converges,value,e,partialExp]
  | succ k ih =>
    simp only [low,partialExp,sum_range_succ] at ih ⊢
    have ep : Converges (exactCount f k) s := conv_scale (conv_pow h k) (1/(k.factorial:ℝ))
    refine ⟨conv_add ih.1 ep,?_⟩
    rw [value_add ih.1 ep,ih.2,exactCount,value_scale,value_pow h]
    ring

theorem prod_conv {I : Type*} (s : Finset I) (F : I→Series) {r : ℝ} (h : ∀ i∈s,Converges (F i) r) :
    Converges (∏ i∈s,F i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using conv_one r
  | @insert i s hi ih =>
    rw [prod_insert hi];exact conv_mul (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

noncomputable def compareTo (F A : Series) (n : ℕ) : ℝ := coeff n F/coeff n A

theorem normalized_mul {A : Series} {ρ r : ℝ} (sm : Smooth (fun n => coeff n A) ρ) (lt : ρ<r)
    {M : Series} (hm : Converges M r) :
    Tendsto (compareTo (M*A) A) atTop (𝓝 (value M ρ)) := by
  have hr : 0≤r := (sm.radius_pos.trans lt).le
  have conv : Summable (fun j => |coeff j M| * r^j) := by
    simpa only [Converges,term,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr _)] using hm
  apply (coefficient_limit sm lt (fun i => coeff i M) conv).congr
  intro n;unfold compareTo
  rw [tsum_eq_sum (s:=range (n+1)) (fun j hj => by simp [shifted,show ¬j≤n by have := (mt Finset.mem_range.mpr hj);omega])]
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj;simp [shifted,show j≤n by have := mem_range.mp hj;omega,div_eq_mul_inv,mul_assoc]

noncomputable def prefixSeries (f : Series) (d : ℕ) := PowerSeries.mk (fun n => if n<d then coeff n f else 0)

theorem prefix_conv (f : Series) (d : ℕ) (s : ℝ) : Converges (prefixSeries f d) s := by
  apply summable_of_ne_finset_zero (s:=range d)
  intro n hn;simp [term,prefixSeries,(mt Finset.mem_range.mpr hn),show ¬n<d by have := (mt Finset.mem_range.mpr hn);omega]

theorem prefix_value (f : Series) (d : ℕ) (s : ℝ) : value (prefixSeries f d) s=∑ n∈range d,term f s n := by
  unfold value
  rw [tsum_eq_sum (s:=range d) (fun n hn => by simp [term,prefixSeries,show ¬n<d by have := (mt Finset.mem_range.mpr hn);omega])]
  apply sum_congr rfl;intro n hn;simp [term,prefixSeries,mem_range.mp hn]

theorem poisson_small (k : ℕ) : Tendsto (fun x : ℝ => partialExp x k * Real.exp (-x)) atTop (𝓝 0) := by
  have step (j : ℕ) : Tendsto (fun x : ℝ => x^j/(j.factorial:ℝ)*Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [zero_div,div_mul_eq_mul_div] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j.factorial:ℝ)
  have sum := tendsto_finset_sum (range k) (fun j _ => step j)
  simpa [partialExp,Finset.sum_mul] using sum

end LabelledAssembly
end

section
namespace LabelledAssembly
open Filter Finset PowerSeries
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I] (D : Components I)

noncomputable def factor (f : Series) : Option ℕ→Series
  | none => 1
  | some k => low f k*sets (-f)
def Supercritical (f : Series) (ρ : ℝ) := ∃ s>ρ,Converges f s
def Divergent (f : Series) (ρ : ℝ) := Tendsto (fun d => ∑ n∈range d,term f ρ n) atTop atTop

theorem restriction_eq (f : Series) (h : constantCoeff f=0) (m) : restriction f m=factor f m*sets f := by
  cases m with
  | none => simp [factor,restriction]
  | some k => rw [factor,restriction,mul_assoc,mul_comm (sets (-f)),sets_inverse h,mul_one]

theorem rectangle_eq (mask : I→Option ℕ) :
    (∏ i,restriction (D.connected i) (mask i))=(∏ i,factor (D.connected i) (mask i))*allObjects D := by
  simp only [restriction_eq _ (D.empty _) _,Finset.prod_mul_distrib,allObjects]

theorem halfAt {f : Series} {ρ} (pos : 0<ρ) (f0 : constantCoeff f=0) (pf : Positive f) (k : ℕ)
    (s) (lt : ρ<s) (hc : Converges f s) :
    Converges (factor f (some k)) s ∧ value (factor f (some k)) ρ=partialExp (value f ρ) k*Real.exp (-value f ρ) := by
  have hs := (pos.trans lt).le
  have hc' := conv_smaller pos.le lt.le hc
  obtain ⟨inv,eq⟩ := inverse_value pos.le f0 pf hc'
  obtain ⟨small,sv⟩ := low_conv_value hc' k
  exact ⟨conv_mul (low_conv_value hc k).1 (inverse_value hs f0 pf hc).1,
    (value_mul small inv).trans (by rw [sv,eq])⟩

theorem divergentRare {f context : Series} {ρ} (f0 : constantCoeff f=0) (hf : Positive f) (pctx : Positive context)
    (sm : Smooth (fun n => coeff n (sets f*context)) ρ) (divg : Divergent f ρ) (k : ℕ) :
    Tendsto (compareTo (low f k*context) (sets f*context)) atTop (𝓝 0) := by
  let A := sets f*context
  have den (n) : 0≤coeff n A := positive_mul (sets_positive f0 hf) pctx n
  have nonneg (n) : 0≤compareTo (low f k*context) A n := div_nonneg (positive_mul (low_positive hf k) pctx _) (den n)
  apply tendsto_order.mpr;constructor
  · intro x hx;exact Eventually.of_forall (fun n => hx.trans_le (nonneg n))
  · intro x hx
    have lim := (poisson_small k).comp divg
    obtain ⟨d,hd⟩ := (lim.eventually_lt_const hx).exists
    let g := prefixSeries f d
    let h := f-g
    have g0 : constantCoeff g=0 := by rw [←coeff_zero_eq_constantCoeff_apply];simp [g,prefixSeries,f0,coeff_zero_eq_constantCoeff]
    have pg : Positive g := by intro n;simp only [g,prefixSeries,coeff_mk];split <;> simp_all [hf n]
    have ph : Positive h := by intro n;simp only [h,g,prefixSeries,map_sub,coeff_mk];split <;> simp_all [hf n]
    have h0 : constantCoeff h=0 := by simp [h,g0,f0]
    have fg : g+h=f := by dsimp [h];abel
    let M := low g k*sets (-g)
    have rg := halfAt sm.radius_pos g0 pg k (ρ+1) (by linarith) (prefix_conv f _ _)
    have transfer := normalized_mul sm (lt_add_one _) rg.1
    have bound : value M ρ<x := by
      rw [show M=factor g (some k) from rfl,rg.2,prefix_value]
      exact hd
    filter_upwards [transfer.eventually_lt_const bound] with n hn
    apply lt_of_le_of_lt _ hn
    apply div_le_div_of_nonneg_right _ (den n)
    have excl : M*A=low g k*sets h*context := by
      change (low g k*sets (-g))*(sets f*context)=_
      rw [←fg,sets_add g0 h0]
      calc
        _ = low g k*(sets g*sets (-g))*sets h*context := by ring
        _ = _ := by rw [sets_inverse g0,mul_one]
    change coeff n (low f k*context)≤coeff n (M*A)
    rw [excl]
    apply bounded_mul (low_positive hf _) pctx _ (fun _ => le_rfl)
    rw [←fg];exact low_split_bound h0 pg ph k

theorem common_radius {ρ : ℝ} (pos : 0<ρ) (F : I→Series) (h : ∀ i,Supercritical (F i) ρ) :
    ∃ s>ρ,∀ i,Converges (F i) s := by
  have finite (T : Finset I) : ∃ s>ρ,∀ i∈T,Converges (F i) s := by
    induction T using Finset.induction_on with
    | empty => exact ⟨ρ+1,by linarith,by simp⟩
    | @insert i T hi ih =>
      obtain ⟨s,lt,old⟩ := ih
      obtain ⟨r,lt',new⟩ := h i
      refine ⟨min s r,lt_min lt lt',?_⟩;intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · exact conv_smaller (pos.trans (lt_min lt lt')).le (min_le_right ..) new
      · exact conv_smaller (pos.trans (lt_min lt lt')).le (min_le_left ..) (old j mem)
  simpa using finite univ

theorem rectangle_limit {ρ : ℝ} (sm : Smooth (fun n => coeff n (allObjects D)) ρ)
    (hyp : ∀ i,Supercritical (D.connected i) ρ ∨ Divergent (D.connected i) ρ) (mask : I→Option ℕ) :
    ∃ l,Tendsto (compareTo (∏ i,restriction (D.connected i) (mask i)) (allObjects D)) atTop (𝓝 l) := by
  classical
  by_cases rare : ∃ i k,mask i=some k ∧ Divergent (D.connected i) ρ
  · obtain ⟨i,k,e,divg⟩ := rare
    let R := ∏ j∈univ.erase i,sets (D.connected j)
    have split : allObjects D=sets (D.connected i)*R := (Finset.mul_prod_erase _ _ (mem_univ i)).symm
    have posR : Positive R := positive_prod _ _ (fun j _ => sets_positive (D.empty j) (D.counts j))
    have pr (j) : Positive (restriction (D.connected j) (mask j)) := by
      cases mask j with
      | none => exact sets_positive (D.empty j) (D.counts j)
      | some k => exact low_positive (D.counts j) _
    have bd (j) : BoundedBy (restriction (D.connected j) (mask j)) (sets (D.connected j)) := by
      cases mask j with
      | none => intro n;exact le_rfl
      | some j' => exact low_le_sets (D.empty _) (D.counts _) _
    have bound : BoundedBy (∏ j,restriction (D.connected j) (mask j)) (low (D.connected i) k*R) := by
      rw [←mul_prod_erase _ _ (mem_univ i),e,restriction]
      exact bounded_mul (low_positive (D.counts i) _) (positive_prod _ _ (fun j _ => pr j)) (fun _ => le_rfl)
        (bounded_prod _ _ _ (fun j _ => pr j) (fun j _ => bd j))
    have lim := divergentRare (D.empty i) (D.counts i) posR (split ▸ sm) divg k
    refine ⟨0,squeeze_zero (fun n => div_nonneg (positive_prod _ _ (fun j _ => pr j) _) (sm.nonnegative n))
      (fun n => div_le_div_of_nonneg_right (bound n) (sm.nonnegative n)) ?_⟩
    rw [split]
    exact lim
  · have finite (i) : Supercritical (factor (D.connected i) (mask i)) ρ := by
      cases e : mask i with
      | none => exact ⟨ρ+1,by linarith,conv_one _⟩
      | some k =>
        rcases hyp i with ⟨r,lt,hc⟩|d
        · exact ⟨r,lt,(halfAt sm.radius_pos (D.empty _) (D.counts _) k r lt hc).1⟩
        · exact (rare ⟨i,k,e,d⟩).elim
    obtain ⟨s,lt,ok⟩ := common_radius sm.radius_pos _ finite
    rw [rectangle_eq D mask]
    exact ⟨_,normalized_mul sm lt (prod_conv _ _ (fun i _ => ok i))⟩

end LabelledAssembly
end

section
namespace LabelledAssembly
open PowerSeries Finset
open scoped PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The argument counts choices of an allowed connected object on a labelled
set of a given size, resolved by its logical type. Size zero is discarded. -/
noncomputable def fromCounts (c : I→ℕ→ℕ) : Components I where
  connected i := PowerSeries.mk (fun n => if n=0 then 0 else (c i n:ℝ)/n.factorial)
  empty i := by rw [←coeff_zero_eq_constantCoeff_apply];simp
  counts i n := by rw [coeff_mk];split <;> positivity

def shiftMask (m : I→Option ℕ) (i : I) := Function.update m i ((m i).map Nat.pred)
noncomputable def restrictedSeries (D : Components I) (m : I→Option ℕ) := ∏ i,restriction (D.connected i) (m i)

theorem deriv_exact (f : Series) (j : ℕ) : d⁄dX (exactCount f (j+1))=exactCount f j*d⁄dX f := by
  simp only [exactCount,Derivation.leibniz,derivative_C,smul_eq_mul,mul_zero,add_zero,zero_add,
    Derivation.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul]
  have fac : 1/((j+1).factorial:ℝ)*(j+1)=1/(j.factorial:ℝ) := by
    rw [Nat.factorial_succ];push_cast;field_simp
  have lift := congrArg (C (R:=ℝ)) fac
  simp only [map_mul,map_add,map_natCast,map_one] at lift
  push_cast
  linear_combination ((f^j)*(d⁄dX f))*lift

theorem deriv_low (f : Series) (k : ℕ) : d⁄dX (low f k)=low f (k-1)*d⁄dX f := by
  induction k with
  | zero => simp [low]
  | succ k ih =>
    cases k with
    | zero => simp [low,exactCount,derivative_one]
    | succ k =>
      rw [show low f (k+1+1)=low f (k+1)+exactCount f (k+1) by simp [low,sum_range_succ],map_add,ih,deriv_exact]
      simp only [Nat.add_sub_cancel]
      rw [←add_mul];congr 1;simp [low,sum_range_succ]

theorem deriv_restriction (f : Series) (f0 : constantCoeff f=0) (m : Option ℕ) :
    d⁄dX (restriction f m)=d⁄dX f*restriction f (m.map Nat.pred) := by
  cases m <;> simp [restriction,d_sets f f0,deriv_low,Nat.pred_eq_sub_one,mul_comm]

theorem diff_prod (s : Finset I) (G : I→Series) :
    d⁄dX (∏ i∈s,G i)=∑ i∈s,d⁄dX (G i)*(∏ j∈s.erase i,G j) := by
  induction s using Finset.induction_on with
  | empty => simp [derivative_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,Derivation.leibniz,ih,sum_insert hi,erase_insert hi]
    simp only [smul_eq_mul,Finset.mul_sum]
    rw [mul_comm (∏ j∈s,G j),add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have ne : j≠i := by rintro rfl;exact hi hj
    rw [Finset.erase_insert_of_ne ne.symm,prod_insert (fun h => hi (Finset.mem_erase.mp h).2)]
    ring

theorem deriv_restricted (D : Components I) (m : I→Option ℕ) :
    d⁄dX (restrictedSeries D m)=∑ i,d⁄dX (D.connected i)*restrictedSeries D (shiftMask m i) := by
  rw [restrictedSeries,diff_prod]
  apply sum_congr rfl;intro i _
  rw [deriv_restriction _ (D.empty _),restrictedSeries,←mul_prod_erase _ _ (mem_univ i)]
  simp only [shiftMask,Function.update_self,mul_assoc]
  congr 2
  apply prod_congr rfl;intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

def allowed (m : Option ℕ) (x : ℕ) : ℝ := match m with
  | none => 1
  | some k => if x<k then 1 else 0

noncomputable def profile (m : I→Option ℕ) (L : List I) : ℝ := ∏ i,allowed (m i) (L.count i)

theorem profile_cons (m : I→Option ℕ) (i : I) (L : List I) :
    profile m (i::L)=profile (shiftMask m i) L := by
  apply prod_congr rfl;intro j _
  by_cases e : j=i
  · subst j;simp only [shiftMask,Function.update_self,List.count_cons_self]
    cases m i with
    | none => rfl
    | some k => simp [allowed,Nat.pred_eq_sub_one,show L.count i+1<k ↔ L.count i<k-1 by omega]
  · simp [shiftMask,e,Ne.symm e]

theorem const_restrict (f : Series) (f0 : constantCoeff f=0) (m) :
    constantCoeff (restriction f m)=allowed m 0 := by
  cases m with
  | none => exact sets_zero f f0
  | some k =>
    cases k with
    | zero => simp [restriction,low,allowed]
    | succ k =>
      simp only [restriction,low,map_sum,exactCount,map_mul,map_pow,f0,constantCoeff_C]
      rw [sum_eq_single 0]
      · simp [allowed]
      · intro j _ hj;simp [zero_pow hj]
      · simp

/-- Choosing the component containing the least unused label gives
binom(n,k) choices of its k other labels. Its shape has c(i,k+1) choices.
The remaining labels are canonically ranked, so the recursion counts each
labelled assembly once. The list supplied to the statistic orders components
by their least labels. -/
noncomputable def tally (c : I→ℕ→ℕ) : ℕ → (List I→ℝ) → ℝ
  | 0,V => V []
  | n+1,V => ∑ i,∑ k∈range (n+1),(n.choose k:ℝ)*c i (k+1)*tally c (n-k) (fun L => V (i::L))
termination_by n => n

theorem tally_profile (c : I→ℕ→ℕ) (n) (m : I→Option ℕ) :
    tally c n (profile m)=coeff n (restrictedSeries (fromCounts c) m)*n.factorial := by
  let D := fromCounts c
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases n with
    | zero =>
      simp only [tally,profile,List.count_nil,restrictedSeries,coeff_zero_eq_constantCoeff_apply,map_prod,
        const_restrict _ ((fromCounts c).empty _) _,Nat.factorial_zero,Nat.cast_one,mul_one]
    | succ n =>
      rw [tally]
      simp_rw [profile_cons]
      have eq := congrArg (coeff n) (deriv_restricted D m)
      rw [coeff_derivative,map_sum] at eq
      simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_derivative] at eq
      change _=coeff (n+1) (restrictedSeries D m)*(↑(n+1).factorial:ℝ)
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,←mul_assoc,eq,sum_mul]
      apply sum_congr rfl;intro i _
      rw [sum_mul];apply sum_congr rfl;intro k hk
      rw [ih (n-k) (by omega)]
      have lk : k≤n := by have := mem_range.mp hk;omega
      have fac : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ)=(n.factorial:ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial lk
      change _ = (coeff (k+1) (D.connected i)*((k:ℝ)+1))*_*_
      have entry : coeff (k+1) (D.connected i)=(c i (k+1):ℝ)/(k+1).factorial := by simp [D,fromCounts]
      rw [entry,Nat.factorial_succ]
      push_cast
      field_simp
      linear_combination (c i (k+1):ℝ)*(coeff (n-k) (restrictedSeries (fromCounts c) (shiftMask m i)))*fac

end LabelledAssembly
end

section
namespace LabelledAssembly
open Filter Finset PowerSeries
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem tally_add (c : I→ℕ→ℕ) (n) (f g : List I→ℝ) :
    tally c n (fun L => f L+g L)=tally c n f+tally c n g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    cases n with
    | zero => simp [tally]
    | succ n =>
      simp only [tally]
      have step (i k) := ih (n-k) (by omega) (fun L => f (i::L)) (fun L => g (i::L))
      simp_rw [step,mul_add,Finset.sum_add_distrib]

theorem tally_scale (c : I→ℕ→ℕ) (n) (b : ℝ) (f : List I→ℝ) :
    tally c n (fun L => b*f L)=b*tally c n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => simp [tally]
    | succ n =>
      simp only [tally,Finset.mul_sum]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro k _
      rw [ih (n-k) (by omega) (fun L => f (i::L))];ring

theorem tally_sum {J : Type*} (c : I→ℕ→ℕ) (n) (T : Finset J) (f : J→List I→ℝ) :
    tally c n (fun L => ∑ j∈T,f j L)=∑ j∈T,tally c n (f j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using tally_scale c n 0 (fun _ => 1)
  | @insert j T hj ih => simp_rw [sum_insert hj,tally_add,ih]

noncomputable def probability (c : I→ℕ→ℕ) (f : List I→ℝ) (n : ℕ) := tally c n f/tally c n (fun _ => 1)

theorem rectangle_probability (c : I→ℕ→ℕ) (m : I→Option ℕ) :
    probability c (profile m)=compareTo (restrictedSeries (fromCounts c) m) (allObjects (fromCounts c)) := by
  let emptyMask := fun _ : I => (none : Option ℕ)
  have eq : profile emptyMask=(fun _ => 1) := by funext L;simp [profile,emptyMask,allowed]
  funext n;rw [probability,←eq,tally_profile,tally_profile,compareTo]
  change _/((coeff n (allObjects (fromCounts c))*(n.factorial:ℝ)))=_
  exact mul_div_mul_right _ _ (by positivity)

def capped (K : ℕ) (L : List I) (i : I) : Fin (K+1) := ⟨min K (L.count i),by omega⟩
def upper (K : ℕ) (u : Fin (K+1)) : Option ℕ := if (u:ℕ)=K then none else some (u+1 : ℕ)

noncomputable def exactVector (K : ℕ) (u : I→Fin (K+1)) (L : List I) : ℝ := if capped K L=u then 1 else 0

theorem point_indicator (K : ℕ) (u : Fin (K+1)) (x : ℕ) :
    allowed (upper K u) x-allowed (some (u:ℕ)) x=if min K x=(u:ℕ) then 1 else 0 := by
  have := u.isLt
  by_cases e : (u:ℕ)=K
  · by_cases h : x<K <;> simp [upper,allowed,e,h,min_def] <;> omega
  · by_cases l : x<(u:ℕ)
    · simp [upper,allowed,e,l,show x<(u:ℕ)+1 by omega,show min K x≠(u:ℕ) by omega]
    · by_cases eq : x=(u:ℕ)
      · subst x;simp [upper,allowed,e,show (u:ℕ)≤K by omega]
      · simp [upper,allowed,e,l,show ¬x<(u:ℕ)+1 by omega,show min K x≠(u:ℕ) by omega]

def face (K : ℕ) (u : I→Fin (K+1)) (T : Finset I) (i : I) : Option ℕ :=
  if i∈T then some (u i:ℕ) else upper K (u i)

theorem indicator_expansion (K : ℕ) (u : I→Fin (K+1)) (L : List I) :
    exactVector K u L=∑ T∈(univ : Finset I).powerset,(-1:ℝ)^T.card*profile (face K u T) L := by
  classical
  let high i := allowed (upper K (u i)) (L.count i)
  let low_ i := allowed (some (u i:ℕ)) (L.count i)
  have test : exactVector K u L=∏ i,(high i-low_ i) := by
    simp only [high,low_,point_indicator]
    by_cases e : capped K L=u
    · have same (i) : min K (L.count i)=(u i:ℕ) := congrArg Fin.val (congrFun e i)
      simp [exactVector,e,same]
    · obtain ⟨i,ne⟩ : ∃ i,capped K L i≠u i := by simpa [funext_iff] using e
      have diff : min K (L.count i)≠(u i:ℕ) := fun he => ne (Fin.ext he)
      rw [exactVector,if_neg e,Finset.prod_eq_zero (mem_univ i) (by simp [diff])]
  rw [test,Finset.prod_sub]
  apply sum_congr rfl;intro T _
  rw [mul_assoc];congr 1
  rw [profile,←Finset.prod_sdiff (Finset.subset_univ T)]
  congr 1
  · apply prod_congr rfl;intro i hi;simp [face,(mem_sdiff.mp hi).2,high]
  · apply prod_congr rfl;intro i hi;simp [face,hi,low_]

theorem every_vector {ρ : ℝ} (c : I→ℕ→ℕ) (sm : Smooth (fun n => coeff n (allObjects (fromCounts c))) ρ)
    (hyp : ∀ i,Supercritical ((fromCounts c).connected i) ρ ∨ Divergent ((fromCounts c).connected i) ρ)
    (K : ℕ) (u : I→Fin (K+1)) : ∃ l,Tendsto (probability c (exactVector K u)) atTop (𝓝 l) := by
  classical
  let masks := face K u
  have rect (T) : ∃ l,Tendsto (probability c (profile (masks T))) atTop (𝓝 l) := by
    rw [rectangle_probability];exact rectangle_limit _ sm hyp _
  choose l conv using rect
  refine ⟨_,(tendsto_finset_sum ((univ : Finset I).powerset) (fun T _ => (tendsto_const_nhds (x:=(-1:ℝ)^T.card)).mul (conv T))).congr ?_⟩
  intro n
  change (∑ T∈(univ : Finset I).powerset,(-1:ℝ)^T.card*probability c (profile (masks T)) n)=_
  rw [probability]
  have e : exactVector K u=(fun L => ∑ T∈(univ : Finset I).powerset,(-1:ℝ)^T.card*profile (masks T) L) := funext (indicator_expansion K u)
  rw [e,tally_sum,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl;intro T _
  rw [tally_scale,probability,div_eq_mul_inv,mul_assoc]

theorem finite_statistic {ρ : ℝ} (c : I→ℕ→ℕ) (sm : Smooth (fun n => coeff n (allObjects (fromCounts c))) ρ)
    (hyp : ∀ i,Supercritical ((fromCounts c).connected i) ρ ∨ Divergent ((fromCounts c).connected i) ρ)
    (K : ℕ) (F : (I→Fin (K+1))→ℝ) :
    ∃ l,Tendsto (probability c (fun L => F (capped K L))) atTop (𝓝 l) := by
  classical
  choose l conv using every_vector c sm hyp K
  refine ⟨_,(tendsto_finset_sum univ (fun u _ => (tendsto_const_nhds (x:=F u)).mul (conv u))).congr ?_⟩
  intro n
  have e : (fun L : List I => F (capped K L))=(fun L => ∑ u,F u*exactVector K u L) := by
    funext L;simp [exactVector,Finset.sum_ite_eq]
  change (∑ u,F u*probability c (exactVector K u) n)=_
  rw [probability,e,tally_sum,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl;intro u _
  rw [tally_scale,probability,div_eq_mul_inv,mul_assoc]

end LabelledAssembly
end

section
namespace StandardForestLogic
open LabelledAssembly Finset PowerSeries Filter
open scoped Topology

/-- A decomposable labelled graph class is determined by its admissible
connected components. Any finite set partition may carry these components. -/
structure GraphLibrary where
  shapes : (n : ℕ)→Finset (SimpleGraph (Fin n))
  connected : ∀ n,∀ G∈shapes n,G.Connected
  invariant : ∀ n,∀ G∈shapes n,∀ H : SimpleGraph (Fin n),Nonempty (G ≃g H) → H∈shapes n

def pieceOf {n : ℕ} (G : SimpleGraph (Fin n)) : Piece 0 0 where
  vertices := n
  edge := G.Adj
  point := Fin.elim0
  mark := Fin.elim0

noncomputable def typeCounts (D : GraphLibrary) (q : ℕ) (i : RankType q 0 0) (n : ℕ) :=
  ((D.shapes n).filter (fun G => typeOf q (pieceOf G)=i)).card

/-- Count labelled graphs, with a statistic of their components. For a set
of n+1 labels there are binom(n,k) choices for the companions of its least
label in a block of size k+1. Each chosen block carries any graph in the
library on its increasing relabelling. The remaining n-k labels repeat
this rule. The empty label set contributes its single empty graph. -/
noncomputable def graphCount (D : GraphLibrary) : ℕ→(List (Piece 0 0)→ℝ)→ℝ
  | 0,V => V []
  | n+1,V => ∑ k∈range (n+1),∑ G∈D.shapes (k+1),
      (n.choose k:ℝ)*graphCount D (n-k) (fun L => V (pieceOf G::L))
termination_by n => n

theorem graphCount_types (D : GraphLibrary) (q n : ℕ) (V : List (RankType q 0 0)→ℝ) :
    graphCount D n (fun L => V (L.map (typeOf q)))=tally (typeCounts D q) n V := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases n with
    | zero => simp [graphCount,tally]
    | succ n =>
      rw [graphCount,tally,Finset.sum_comm]
      apply sum_congr rfl;intro k hk
      have sub (G : SimpleGraph (Fin (k+1))) := ih (n-k) (by omega) (fun L => V (typeOf q (pieceOf G)::L))
      simp only [List.map_cons];simp_rw [sub]
      rw [←Finset.sum_fiberwise_of_maps_to (t:=univ) (g:=fun G : SimpleGraph (Fin (k+1)) => typeOf q (pieceOf G)) (fun _ _ => mem_univ _) ]
      apply sum_congr rfl;intro i _
      have fold : (∑ G∈(D.shapes (k+1)).filter (fun G => typeOf q (pieceOf G)=i),
        (n.choose k:ℝ)*tally (typeCounts D q) (n-k) (fun L => V (typeOf q (pieceOf G)::L)))=
        ∑ _G∈(D.shapes (k+1)).filter (fun G => typeOf q (pieceOf G)=i),
        (n.choose k:ℝ)*tally (typeCounts D q) (n-k) (fun L => V (i::L)) := by
          apply sum_congr rfl;intro G hG;rw [(mem_filter.mp hG).2]
      rw [fold,sum_const,nsmul_eq_mul,typeCounts];ring

noncomputable def graphEGF (D : GraphLibrary) : ℕ→ℝ :=
  fun n => graphCount D n (fun _ => 1)/(n.factorial:ℝ)

noncomputable def logicalProbability (D : GraphLibrary) (φ : Formula q 0 0) (n : ℕ) : ℝ := by
  classical exact graphCount D n (fun L => if Holds φ L then 1 else 0)/graphCount D n (fun _ => 1)

theorem graphs_normalized (D : GraphLibrary) (q n : ℕ) :
    graphEGF D n=coeff n (allObjects (fromCounts (typeCounts D q))) := by
  let c := typeCounts D q
  let mask := fun _ : RankType q 0 0 => (none : Option ℕ)
  have e : profile mask=(fun _ => 1) := by funext L;simp [profile,mask,allowed]
  have raw := graphCount_types D q n (fun _ => (1:ℝ))
  unfold graphEGF;rw [raw,←e,tally_profile,mul_div_cancel_right₀ _ (by positivity)]
  rfl

/-- The component criterion. For each logical rank, smooth labelled counts
and the connected-type EGF dichotomy suffice for all MSO probabilities.
The assertion concerns the uniform labelled class itself, with sizes n
computed by decomposing a labelled graph at its least unused vertex. -/
theorem component_criterion (D : GraphLibrary) (q : ℕ) (ρ : ℝ) (smooth : Smooth (graphEGF D) ρ)
    (components : ∀ i : RankType q 0 0,Supercritical ((fromCounts (typeCounts D q)).connected i) ρ ∨
      Divergent ((fromCounts (typeCounts D q)).connected i) ρ) (φ : Formula q 0 0) :
    ∃ l,Tendsto (logicalProbability D φ) atTop (𝓝 l) := by
  classical
  let c := typeCounts D q
  let K := threshold q 0 0
  let statistic (u : RankType q 0 0→Fin (K+1)) : ℝ := if Reads φ (∑ i,(u i:ℕ) • i) then 1 else 0
  have canRead (L : List (Piece 0 0)) : (if Holds φ L then (1:ℝ) else 0)=statistic (capped K (L.map (typeOf q))) := by
    have hist : (∑ i,((capped K (L.map (typeOf q)) i):ℕ) • i)=diagram q L := by
      unfold diagram;rw [←ForestLogic.histogram]
      apply sum_congr rfl;intro i _
      exact ForestLogic.cap_nsmul (stable_types q 0 0) _ i
    simp only [statistic,hist,semantics]
  have eq : logicalProbability D φ=probability c (fun L => statistic (capped K L)) := by
    funext n;unfold logicalProbability probability
    have num := graphCount_types D q n (fun L => statistic (capped K L))
    have den := graphCount_types D q n (fun _ => (1:ℝ))
    simp_rw [canRead];rw [num,den]
  rw [eq]
  apply finite_statistic _ _ components K statistic
  convert smooth using 1
  funext n;exact (graphs_normalized D q n).symm

end StandardForestLogic
end

section
namespace StandardForestLogic
open LabelledAssembly Finset PowerSeries Filter
open scoped Topology

/-- The finite sample space on [n]. On a nonempty label set an outcome
records the other labels in the component of the least label, the actual
connected graph on that component, and an outcome on the remaining labels
in increasing order. This gives a canonical ordered representation of a
set partition decorated with connected components. -/
def sampleLayer (D : GraphLibrary) : (n : ℕ) → (∀ i, i < n → Type) → Type
  | 0, _ => PUnit
  | n+1, step => (k : Fin (n+1)) × ((univ : Finset (Fin n)).powersetCard k) ×
      (D.shapes (k+1)) × step (n-k) (Nat.lt_succ_of_le (Nat.sub_le ..))

def Sample (D : GraphLibrary) (n : ℕ) : Type := Nat.strongRecOn n (sampleLayer D)

theorem sample_zero (D : GraphLibrary) : Sample D 0 = PUnit := by
  unfold Sample
  rw [Nat.strongRecOn_eq]
  rfl

theorem sample_succ (D : GraphLibrary) (n : ℕ) : Sample D (n+1) =
    ((k : Fin (n+1)) × ((univ : Finset (Fin n)).powersetCard k) × (D.shapes (k+1)) × Sample D (n-k)) := by
  unfold Sample
  rw [Nat.strongRecOn_eq]
  rfl

noncomputable instance sampleFinite (D : GraphLibrary) : ∀ n,Fintype (Sample D n)
  | 0 => by rw [sample_zero];infer_instance
  | n+1 => by
    rw [sample_succ]
    letI (k : Fin (n+1)) : Fintype (Sample D (n-k)) := sampleFinite D (n-k)
    infer_instance
termination_by n => n

noncomputable def componentList (D : GraphLibrary) : (n : ℕ)→Sample D n→List (Piece 0 0)
  | 0,_ => []
  | n+1,z => by
    rw [sample_succ] at z
    exact pieceOf z.2.2.1.val::componentList D (n-z.1) z.2.2.2
termination_by n => n

theorem count_sample (D : GraphLibrary) (n : ℕ) (V : List (Piece 0 0)→ℝ) :
    graphCount D n V=∑ x : Sample D n,V (componentList D n x) := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases n with
    | zero =>
      rw [graphCount]
      have empty (z : Sample D 0) : componentList D 0 z=[] := by rw [componentList]
      simp_rw [empty,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have size : Fintype.card (Sample D 0)=1 := by
        apply Fintype.card_eq_one_iff.mpr
        rw [sample_zero];exact ⟨PUnit.unit,fun _ => rfl⟩
      simp [size]
    | succ n =>
      let parts := (k : Fin (n+1)) × ((univ : Finset (Fin n)).powersetCard k) × (D.shapes (k+1)) × Sample D (n-k)
      let eq : Sample D (n+1)=parts := by rw [sample_succ]
      let E : Sample D (n+1) ≃ parts := Equiv.cast eq
      have value (z : Sample D (n+1)) : componentList D (n+1) z =
          pieceOf (E z).2.2.1.val::componentList D (n-(E z).1) (E z).2.2.2 := by rw [componentList];rfl
      let W (z : parts) := V (pieceOf z.2.2.1.val::componentList D (n-z.1) z.2.2.2)
      trans ∑ z,W z
      swap
      · rw [←E.sum_comp W];apply sum_congr rfl;intro z _;rw [value]
      change graphCount D (n+1) V=∑ z : parts,V (pieceOf z.2.2.1.val::componentList D (n-z.1) z.2.2.2)
      rw [graphCount,Fintype.sum_sigma]
      rw [←Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl;intro k _
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      have card : Fintype.card ↥((univ : Finset (Fin n)).powersetCard k)=n.choose k := by
        rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      let Z := ∑ G : D.shapes (k+1),∑ x : Sample D (n-k),V (pieceOf G.val::componentList D (n-k) x)
      change _ = ∑ _x : ((univ : Finset (Fin n)).powersetCard k),Z
      rw [Finset.sum_const,card_univ,card,nsmul_eq_mul]
      dsimp only [Z]
      rw [Finset.mul_sum,←Finset.sum_coe_sort (D.shapes (k+1))
        (fun G => (n.choose k:ℝ)*graphCount D (n-k) (fun L => V (pieceOf G::L)))]
      apply sum_congr rfl;intro G _
      rw [ih (n-k) (by omega)]

/-- The numerator counts the uniform sample points directly. -/
noncomputable def uniformProbability (D : GraphLibrary) (φ : Formula q 0 0) (n : ℕ) : ℝ := by
  classical exact ((univ : Finset (Sample D n)).filter (fun x => Holds φ (componentList D n x))).card /
    (Fintype.card (Sample D n):ℝ)

theorem uniform_eq (D : GraphLibrary) (φ : Formula q 0 0) : uniformProbability D φ=logicalProbability D φ := by
  classical
  funext n
  rw [logicalProbability,count_sample,count_sample]
  simp [uniformProbability,Finset.sum_boole]

theorem uniform_component_criterion (D : GraphLibrary) (q : ℕ) (ρ : ℝ) (smooth : Smooth (graphEGF D) ρ)
    (components : ∀ i : RankType q 0 0, Supercritical ((fromCounts (typeCounts D q)).connected i) ρ ∨
      Divergent ((fromCounts (typeCounts D q)).connected i) ρ) (φ : Formula q 0 0) :
    ∃ l,Tendsto (uniformProbability D φ) atTop (𝓝 l) := by
  rw [uniform_eq];exact component_criterion D q ρ smooth components φ

end StandardForestLogic
end
