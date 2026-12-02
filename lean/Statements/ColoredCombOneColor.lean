module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Pairwise
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Multiweighted
open Finset
noncomputable section

/-- Blocks numbered by their first labels. The entries of each weight
form a weak composition of the block's size minus one. -/
structure Part (n k r : ℕ) where
  block : Fin n→Fin k
  onto : Function.Surjective block
  ordered : ∀ (a : Fin k) (x : Fin n), a<block x → ∃ y<x, block y=a
  wt : Fin k→Fin r→ℕ
  total : ∀ b, (∑ t,wt b t)+1=(univ.filter (block ·=b)).card

@[ext] theorem Part.ext {n k r} (a b : Part n k r) (blocks : a.block=b.block) (ws : a.wt=b.wt) : a=b := by
  cases a; cases b; congr

theorem Part.wt_le {n k r} (p : Part n k r) (b : Fin k) (i : Fin r) : p.wt b i≤n := by
  have e := p.total b
  have a : p.wt b i≤∑ t, p.wt b t := single_le_sum (fun t _ => Nat.zero_le (p.wt b t)) (mem_univ i)
  have u : (univ.filter (p.block ·=b)).card ≤ n := le_trans (card_le_card (filter_subset _ _)) (by simp)
  exact a.trans ((Nat.le_succ _).trans (e.trans_le u))

instance {n k r} : Finite (Part n k r) := by
  let embed (p : Part n k r) : (Fin n→Fin k) × (Fin k→Fin r→Fin (n+1)) :=
    (p.block,fun b t => ⟨p.wt b t,Nat.lt_succ_of_le (p.wt_le b t)⟩)
  refine Finite.of_injective embed (fun p q e => ?_)
  apply Part.ext _ _ (congrArg Prod.fst e)
  funext b t
  exact congrArg (fun z : (Fin n→Fin k) × (Fin k→Fin r→Fin (n+1)) => (z.2 b t).val) e

instance {n k r} : Fintype (Part n k r) := Fintype.ofFinite _

/-- Sum over the blocks or labels in one fiber. -/
def fiberSum {α β M : Type*} [Fintype α] [DecidableEq β] [AddCommMonoid M]
    (f : α→β) (x : β) (v : α→M) : M := ∑ a with f a=x,v a

theorem fiber_total {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β] [AddCommMonoid M]
    (f : α→β) (v : α→M) : ∑ b,fiberSum f b v=∑ a,v a := by
  classical
  exact sum_fiberwise_of_maps_to (fun a (_ : a∈univ) => mem_univ (f a)) v

theorem fiber_comp {α β γ M : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    [AddCommMonoid M] (f : α→β) (g : β→γ) (x : γ) (v : α→M) :
    fiberSum (g ∘ f) x v=fiberSum g x (fun b => fiberSum f b v) := by
  classical
  let s := univ.filter (fun a => g (f a)=x)
  let t := univ.filter (fun b => g b=x)
  have ht : ∀ a∈s, f a∈t := by simp [s,t]
  change (∑ a∈s,v a)=∑ b∈t, fiberSum f b v
  rw [← sum_fiberwise_of_maps_to ht v]
  apply sum_congr rfl
  intro b hb
  have gb : g b=x := (mem_filter.mp hb).2
  have eq : s.filter (fun a => f a=b)=univ.filter (fun a => f a=b) := by
    ext a
    simp [s]; aesop
  rw [eq]; rfl

theorem Part.fiber_size {n k r} (p : Part n k r) (b : Fin k) :
    fiberSum p.block b (fun _ => 1)=(∑ t,p.wt b t)+1 := by
  exact (card_eq_sum_ones _).symm.trans (p.total b).symm

/-- Coarsening composes the block maps and adds the surplus weights. -/
def Part.compose {n k j r} (p : Part n k r) (q : Part k j r) : Part n j r where
  block := q.block ∘ p.block
  onto := q.onto.comp p.onto
  ordered := by
    intro a x h
    obtain ⟨u,hu,gu⟩ := q.ordered a (p.block x) h
    obtain ⟨y,hy,fy⟩ := p.ordered u x hu
    exact ⟨y,hy,by simp [fy,gu]⟩
  wt := fun b t => q.wt b t+fiberSum q.block b (fun z => p.wt z t)
  total := by
    intro b
    have h := fiber_comp p.block q.block b (fun _ => (1:ℕ))
    simp only [p.fiber_size] at h
    rw [sum_add_distrib]
    rw [show (univ.filter ((q.block ∘ p.block) ·=b)).card=
      fiberSum (q.block ∘ p.block) b (fun _ => (1:ℕ)) from card_eq_sum_ones _,h]
    unfold fiberSum
    rw [sum_add_distrib,sum_comm]
    rw [show (∑ a with q.block a=b, (1:ℕ))=(univ.filter (q.block ·=b)).card from (card_eq_sum_ones _).symm,← q.total]
    ac_rfl

theorem Part.compose_injective {n k j r} (p : Part n k r) : Function.Injective (@Part.compose n k j r p) := by
  intro a b e
  have f : a.block=b.block := p.onto.right_cancellable.mp (congrArg Part.block e)
  apply Part.ext _ _ f
  funext i t
  have eq := congrArg (fun z : Part n j r => z.wt i t) e
  change a.wt i t+fiberSum a.block i _ = b.wt i t+fiberSum b.block i _ at eq
  rw [f] at eq
  exact Nat.add_right_cancel eq

end
end Multiweighted

namespace Multiweighted
open Finset
noncomputable section

@[simp] theorem eq_fiber {α : Type*} [Fintype α] [DecidableEq α] (b : α) :
    univ.filter (·=b)={b} := by ext; simp

def Part.one (n r : ℕ) : Part n n r where
  block := id
  onto := Function.surjective_id
  ordered := fun a _ h => ⟨a,h,rfl⟩
  wt := fun _ _ => 0
  total := by simp

theorem Part.blocks_le {n k r} (p : Part n k r) : k≤n := by
  simpa using Fintype.card_le_of_surjective _ p.onto

theorem Part.unique_top_level {n r} (p : Part n n r) : p=Part.one n r := by
  have inj := (Finite.injective_iff_surjective).mpr p.onto
  have sm : StrictMono p.block := by
    intro a b h
    by_contra! rev
    have ne := inj.ne h.ne
    obtain ⟨z,hz,eq⟩ := p.ordered (p.block b) a (lt_of_le_of_ne rev ne.symm)
    exact (h.trans_le (le_of_eq (inj eq).symm)).asymm hz
  have blocks : p.block=id := sm.eq_id
  apply Part.ext p _ blocks
  funext b t
  have tot := p.total b
  have card : (univ.filter (p.block ·=b)).card=1 := by rw [blocks]; exact (congrArg Finset.card (eq_fiber b)).trans (card_singleton b)
  rw [card] at tot
  have le : p.wt b t≤∑ i,p.wt b i := single_le_sum (fun i _ => Nat.zero_le (p.wt b i)) (mem_univ t)
  change p.wt b t=0
  exact Nat.eq_zero_of_le_zero (le.trans_eq (Nat.add_right_cancel (show (∑ i,p.wt b i)+1=0+1 from tot)))

theorem Part.one_compose {n k r} (p : Part n k r) : (Part.one n r).compose p=p := by
  apply Part.ext
  · rfl
  · funext b t; simp [Part.compose,Part.one,fiberSum]

theorem Part.compose_one {n k r} (p : Part n k r) : p.compose (Part.one k r)=p := by
  apply Part.ext
  · rfl
  · funext b t
    change 0+(∑ a with a=b,p.wt a t)=p.wt b t
    rw [eq_fiber b,sum_singleton,zero_add]

theorem Part.compose_assoc {n k j z r} (a : Part n k r) (b : Part k j r) (c : Part j z r) :
    (a.compose b).compose c = a.compose (b.compose c) := by
  apply Part.ext
  · rfl
  · funext i t
    simp only [Part.compose,fiber_comp]
    simp [fiberSum,sum_add_distrib,add_assoc]

/-- A multiweighted set partition with any possible number of blocks. -/
abbrev Weighted (n r : ℕ) := Σ k : Fin (n+1), Part n k.val r

def Part.asWeighted {n k r} (p : Part n k r) : Weighted n r := ⟨⟨k,Nat.lt_succ_of_le p.blocks_le⟩,p⟩

/-- Comparable partitions are related by a merging of blocks with a
nonnegative vector of surplus of size one less than each merging fiber. -/
instance {n r} : PartialOrder (Weighted n r) where
  le p q := ∃ s : Part p.1 q.1 r, p.2.compose s=q.2
  le_refl p := ⟨Part.one _ _,p.2.compose_one⟩
  le_trans p q c := by
    rintro ⟨s,hs⟩ ⟨z,hz⟩
    exact ⟨s.compose z,(p.2.compose_assoc s z).symm.trans ((congrArg (·.compose z) hs).trans hz)⟩
  le_antisymm p q := by
    rcases p with ⟨i,p⟩; rcases q with ⟨j,q⟩
    rintro ⟨s,hs⟩ ⟨z,_⟩
    have e : i=j := Fin.ext (le_antisymm z.blocks_le s.blocks_le)
    subst j
    rw [s.unique_top_level,p.compose_one] at hs
    change p=q at hs
    subst q; rfl

instance {n r} : OrderBot (Weighted n r) where
  bot := (Part.one n r).asWeighted
  bot_le p := ⟨p.2,p.2.one_compose⟩

end
end Multiweighted

namespace ColoredComb

/-- The largest of the k+1 colors is indexed by k. -/
inductive Tree (n k : ℕ) where
  | leaf (x : Fin n)
  | node (color : Fin (k+1)) (l r : Tree n k)
  deriving DecidableEq

namespace Tree
variable {n k : ℕ}

def first : Tree n k → Fin n
  | .leaf x => x
  | .node _ l _ => l.first

def leaves : Tree n k → List (Fin n)
  | .leaf x => [x]
  | .node _ l r => l.leaves ++ r.leaves

def lowerRoot (c : Fin (k+1)) : Tree n k → Prop
  | .leaf _ => True
  | .node d _ _ => d<c

def admissible (t : Tree n k) := lowerRoot (Fin.last k) t

def valid : Tree n k → Prop
  | .leaf _ => True
  | .node c l r => l.valid ∧ r.valid ∧ l.first<r.first ∧ lowerRoot c r

end Tree


structure Allowed (n k : ℕ) where
  tree : Tree n k
  valid : tree.valid
  allowed : tree.admissible
  support : tree.leaves.Perm (List.ofFn (fun i : Fin n => i))

end ColoredComb

noncomputable section

namespace ColoredComb.OneColor
open Multiweighted Finset

/-- With n+2 labels, remove the discrete bottom partition. -/
abbrev Vertex (n : ℕ) := {p : Weighted (n+2) 1 // p ≠ ⊥}

private theorem blocks_lt {n r : ℕ} {p q : Weighted n r} (lt : p < q) :
    q.1.val < p.1.val := by
  obtain ⟨s,hs⟩ := lt.le
  apply lt_of_le_of_ne s.blocks_le
  intro equal
  rcases p with ⟨a,p⟩
  rcases q with ⟨b,q⟩
  have e : a=b := Fin.ext equal.symm
  subst b
  change p.compose s=q at hs
  rw [s.unique_top_level,p.compose_one] at hs
  subst q
  exact lt.ne rfl

private theorem positive {n} (p : Vertex n) : 0 < p.val.1.val :=
  Nat.zero_lt_of_lt (p.val.2.block 0).isLt

private theorem bounded {n} (p : Vertex n) : p.val.1.val ≤ n+1 := by
  have := blocks_lt (lt_of_le_of_ne (show ⊥ ≤ p.val from bot_le) p.property.symm)
  exact Nat.le_of_lt_succ this

/-- Rank in the order complex above the bottom, starting with zero. -/
def rank {n} (p : Vertex n) : Fin (n+1) := ⟨n+1-p.val.1.val,by have := positive p; omega⟩

theorem rank_strict {n} : StrictMono (@rank n) := by
  intro p q pq
  have a := bounded p
  have b := blocks_lt (show p.val < q.val from pq)
  change n+1-p.val.1.val < n+1-q.val.1.val
  omega

abbrev Simplex (n m : ℕ) := Fin m ↪o Vertex n

/-- With n+2 labels there are no chains in dimension n+1. -/
theorem no_higher_simplex (n : ℕ) : IsEmpty (Simplex n (n+2)) := by
  refine ⟨fun c => ?_⟩
  have h := Fintype.card_le_of_injective _ ((rank_strict.comp c.strictMono).injective)
  simp at h

private theorem rank_top {n} (c : Simplex n (n+1)) (i : Fin (n+1)) :
    rank (c i) = i := congrFun (rank_strict.comp c.strictMono).eq_id i

private theorem final_blocks {n} (c : Simplex n (n+1)) : (c (Fin.last n)).val.1.val = 1 := by
  have h := congrArg Fin.val (rank_top c (Fin.last n))
  have z := bounded (c (Fin.last n))
  change n+1-(c (Fin.last n)).val.1.val = n at h
  omega

private theorem unique_final {n} (p q : Vertex n)
    (hp : p.val.1.val=1) (hq : q.val.1.val=1) : p=q := by
  apply Subtype.ext
  rcases p with ⟨⟨⟨i,hi⟩,p⟩,_⟩
  rcases q with ⟨⟨⟨j,hj⟩,q⟩,_⟩
  change i=1 at hp
  change j=1 at hq
  subst i
  subst j
  have blocks : p.block=q.block := Subsingleton.elim _ _
  have e : p=q := by
    apply Multiweighted.Part.ext _ _ blocks
    funext b t
    have psize := p.total b
    have qsize := q.total b
    rw [blocks] at psize
    have ht : t = 0 := Subsingleton.elim _ _
    simp [ht] at psize qsize ⊢
    omega
  cases e
  rfl

def face {n m} (i : Fin (m+1)) (c : Simplex n (m+1)) : Simplex n m :=
  (Fin.succAboveOrderEmb i).trans c

private theorem last_face_injective (n : ℕ) :
    Function.Injective (face (n := n) (Fin.last n)) := by
  intro c d h
  apply DFunLike.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact unique_final _ _ (final_blocks c) (final_blocks d)
  · simpa [face] using DFunLike.congr_fun h j

private theorem other_face {n} (i : Fin (n+1)) (hi : i≠Fin.last n) (c d : Simplex n (n+1)) :
    face i c ≠ face (Fin.last n) d := by
  intro h
  obtain ⟨j,hj⟩ := (Fin.range_succAboveOrderEmb i ▸
    (show Fin.last n ∈ ({i}ᶜ : Set (Fin (n+1))) from hi.symm))
  have hface := DFunLike.congr_fun h j
  change c (Fin.succAboveOrderEmb i j) = d (Fin.succAboveOrderEmb (Fin.last n) j) at hface
  rw [hj] at hface
  have e := congrArg rank hface
  rw [rank_top,rank_top] at e
  exact (Fin.succAbove_ne _ _ e.symm)

variable (F : Type*) [Field F]

/-- The augmented simplicial coboundary on the order complex. Chain lengths
count vertices, so a length-zero chain is the augmented degree −1 simplex. -/
def coboundary (n m : ℕ) : (Simplex n m → F) →ₗ[F] (Simplex n (m+1) → F) where
  toFun f c := ∑ i : Fin (m+1), (-1:F)^i.val * f (face i c)
  map_add' a b := by ext c; simp [mul_add,sum_add_distrib]
  map_smul' a f := by ext c; simp [Finset.mul_sum,mul_left_comm]

/-- Every top-dimensional cochain is a cocycle since longer chains are
absent. Top reduced cohomology is thus this quotient by coboundaries. -/
abbrev TopReduced (n : ℕ) :=
  (Simplex n (n+1) → F) ⧸ LinearMap.range (coboundary F n n)

/-- Prescribe the primitive on last faces only. They are distinct for
distinct maximal chains and disjoint from every nonlast face. -/
theorem coboundary_onto (n : ℕ) : Function.Surjective (coboundary F n n) := by
  classical
  intro f
  let extend (s : Simplex n n) : F :=
    if h : ∃ d : Simplex n (n+1), face (Fin.last n) d = s then
      (-1:F)^n * f h.choose else 0
  refine ⟨extend,funext (fun c => ?_)⟩
  change (∑ i : Fin (n+1), (-1:F)^i.val * extend (face i c)) = f c
  rw [Fintype.sum_eq_single (Fin.last n)]
  · have h : ∃ d : Simplex n (n+1), face (Fin.last n) d = face (Fin.last n) c := ⟨c,rfl⟩
    have e : h.choose = c := last_face_injective _ h.choose_spec
    simp [extend,h,e,← mul_assoc,← mul_pow]
  · intro i hi
    have h : ¬∃ d : Simplex n (n+1), face (Fin.last n) d = face i c :=
      fun ⟨d,e⟩ => other_face i hi c d e.symm
    simp [extend,h]

theorem cohomology_vanishes (n : ℕ) : Subsingleton (TopReduced F n) :=
  Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (coboundary_onto F n))

theorem no_comb (n : ℕ) : IsEmpty (Allowed (n+2) 0) := by
  refine ⟨fun ⟨t,_,h,s⟩ => ?_⟩
  have len := s.length_eq
  cases t with
  | leaf x => simp [Tree.leaves] at len
  | node c l r =>
    change c < Fin.last 0 at h
    exact Nat.not_lt_zero _ (show c.val < 0 from h)

/-- For any n+2 labels and one color, the root restriction leaves the empty
family. That family is a basis of the actual degree-n reduced cohomology. -/
theorem one_color_basis (n : ℕ) :
    ∃ b : Module.Basis (Allowed (n+2) 0) F (TopReduced F n), ∀ i, b i = 0 := by
  let := no_comb n
  let := cohomology_vanishes F n
  exact ⟨Module.Basis.empty _,fun i => isEmptyElim i⟩

end ColoredComb.OneColor
