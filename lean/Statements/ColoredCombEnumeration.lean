module

public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Preorder.Finite
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

section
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

theorem first_mem (t : Tree n k) : t.first∈t.leaves := by
  induction t with
  | leaf x => simp [first,leaves]
  | node c l r ih _ => exact List.mem_append_left _ ih

theorem first_min {t : Tree n k} (ht : t.valid) {x} (hx : x∈t.leaves) : t.first≤x := by
  induction t with
  | leaf y =>
    obtain rfl : x=y := by simpa [leaves] using hx
    exact le_rfl
  | node c l r il ir =>
    rcases ht with ⟨hl,hr,lt,_⟩
    rcases List.mem_append.mp hx with a|b
    · exact il hl a
    · exact lt.le.trans (ir hr b)
end Tree

variable {n k : ℕ}

abbrev Forest (n k : ℕ) := List (Tree n k)

/-- The blocks are stored in descending order of their minimal label. This puts
the final block of ordinary increasing-minimum order at the head of the list. -/
def ordered : Forest n k → Prop := List.Pairwise (fun a b => b.first<a.first)

def valid (f : Forest n k) := ∀ t∈f,t.valid

def labels (f : Forest n k) := f.flatMap Tree.leaves

/-- Split a largest-color root. Otherwise join the first two available trees
using the largest color. A single admissible tree is fixed. -/
def toggle : Forest n k → Forest n k
  | [] => []
  | .node c l r :: tail =>
    if c=Fin.last k then r::l::tail else
      match tail with
      | [] => [.node c l r]
      | a::s => .node (Fin.last k) a (.node c l r)::s
  | .leaf x :: [] => [.leaf x]
  | .leaf x :: a::s => .node (Fin.last k) a (.leaf x)::s

theorem toggle_join {b a : Tree n k} {s : Forest n k} (hb : b.admissible) :
    toggle (b::a::s) = .node (Fin.last k) a b :: s := by
  cases b with
  | leaf _ => rfl
  | node c l r => exact if_neg (ne_of_lt hb)

theorem toggle_single {b : Tree n k} (hb : b.admissible) : toggle [b]=[b] := by
  cases b with
  | leaf _ => rfl
  | node c l r => exact if_neg (ne_of_lt hb)

theorem toggle_split (a b : Tree n k) (s : Forest n k) :
    toggle (.node (Fin.last k) a b :: s) = b::a::s := by simp [toggle]

theorem forbidden {b : Tree n k} (h : ¬b.admissible) :
    ∃ l r,b=.node (Fin.last k) l r := by
  cases b with
  | leaf _ => exact False.elim (h trivial)
  | node c l r =>
    have e : c=Fin.last k := le_antisymm (Fin.le_last _) (le_of_not_gt h)
    exact ⟨l,r,by rw [e]⟩

theorem toggle_involutive {f : Forest n k} (hf : valid f) : toggle (toggle f)=f := by
  cases f with
  | nil => rfl
  | cons b rem =>
    by_cases h : b.admissible
    · cases rem with
      | nil => rw [toggle_single h,toggle_single h]
      | cons a s => rw [toggle_join h,toggle_split]
    · obtain ⟨l,r,rfl⟩ := forbidden h
      rw [toggle_split,toggle_join (show r.admissible from (hf (.node (Fin.last k) l r) List.mem_cons_self).2.2.2)]

theorem toggle_valid {f : Forest n k} (hf : valid f) (ho : ordered f) :
    valid (toggle f) ∧ ordered (toggle f) := by
  cases f with
  | nil => exact ⟨hf,ho⟩
  | cons b rem =>
    rw [ordered,List.pairwise_cons] at ho
    by_cases h : b.admissible
    · cases rem with
      | nil => rw [toggle_single h]; exact ⟨hf,List.pairwise_cons.mpr ho⟩
      | cons a s =>
        have ha := ho.1 a (by simp)
        have rest := List.pairwise_cons.mp ho.2
        rw [toggle_join h]
        constructor
        · intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · exact ⟨hf _ (by simp),hf _ (by simp),ha,h⟩
          · exact hf _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
        · exact List.pairwise_cons.mpr ⟨rest.1,rest.2⟩
    · obtain ⟨l,r,rfl⟩ := forbidden h
      have H := hf _ (List.mem_cons_self)
      rw [toggle_split]
      constructor
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact H.2.1
        rcases List.mem_cons.mp ht with rfl|ht
        · exact H.1
        · exact hf _ (List.mem_cons_of_mem _ ht)
      · apply List.pairwise_cons.mpr
        constructor
        · intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · exact H.2.2.1
          · exact lt_trans (ho.1 t ht) H.2.2.1
        · exact List.pairwise_cons.mpr ho

theorem toggle_labels (f : Forest n k) : (labels (toggle f)).Perm (labels f) := by
  cases f with
  | nil => rfl
  | cons b rem =>
    by_cases h : b.admissible
    · cases rem with
      | nil => rw [toggle_single h]
      | cons a s =>
        rw [toggle_join h]
        simpa only [labels,List.flatMap_cons,Tree.leaves,List.append_assoc] using
          List.perm_append_comm_assoc a.leaves b.leaves (labels s)
    · obtain ⟨l,r,rfl⟩ := forbidden h
      rw [toggle_split]
      simpa only [labels,List.flatMap_cons,Tree.leaves,List.append_assoc] using
        List.perm_append_comm_assoc r.leaves l.leaves (labels rem)

def singleton (f : Forest n k) := ∃ t,f=[t] ∧ t.admissible

theorem singleton_fixed {f : Forest n k} (h : singleton f) : toggle f=f := by
  obtain ⟨t,rfl,h⟩ := h
  exact toggle_single h

theorem moving_length {f : Forest n k} (ne : f≠[]) (moving : ¬singleton f) :
    (toggle f).length+1=f.length ∨ f.length+1=(toggle f).length := by
  cases f with
  | nil => exact (ne rfl).elim
  | cons b rem =>
    by_cases h : b.admissible
    · cases rem with
      | nil => exact (moving ⟨b,rfl,h⟩).elim
      | cons a s => rw [toggle_join h]; exact Or.inl rfl
    · obtain ⟨l,r,rfl⟩ := forbidden h
      rw [toggle_split]
      exact Or.inr rfl

/-- A partition of all n labels into nonempty blocks, equipped with one
normalized colored comb on each block and listed by decreasing minimum. -/
structure Decorated (n k : ℕ) where
  forest : Forest n k
  nonempty : forest≠[]
  trees : valid forest
  decreasing : ordered forest
  support : (labels forest).Perm (List.ofFn (fun i : Fin n => i))

@[ext] theorem Decorated.ext {f g : Decorated n k} (e : f.forest=g.forest) : f=g := by
  cases f; cases g; congr

def pairForest (f : Decorated n k) : Decorated n k where
  forest := toggle f.forest
  trees := (toggle_valid f.trees f.decreasing).1
  decreasing := (toggle_valid f.trees f.decreasing).2
  support := (toggle_labels _).trans f.support
  nonempty := by
    intro e
    have := toggle_involutive f.trees
    rw [e] at this
    exact f.nonempty this.symm

theorem pair_pair (f : Decorated n k) : pairForest (pairForest f)=f :=
  Decorated.ext (toggle_involutive f.trees)

theorem pair_moving {f : Decorated n k} (hf : ¬singleton f.forest) :
    ¬singleton (pairForest f).forest := by
  intro H
  apply hf
  have e : f=pairForest f := (pair_pair f).symm.trans (Decorated.ext (singleton_fixed H))
  rwa [e]

theorem pair_parity {f : Decorated n k} (h : ¬singleton f.forest) :
    f.forest.length%2+(pairForest f).forest.length%2=1 := by
  change f.forest.length%2+(toggle f.forest).length%2=1
  rcases moving_length f.nonempty h with a|a <;> omega

abbrev EvenBlocks (n k : ℕ) := {f : Decorated n k // f.forest.length%2=0}
abbrev OddMoving (n k : ℕ) := {f : Decorated n k // f.forest.length%2=1 ∧ ¬singleton f.forest}

theorem even_moves {f : Decorated n k} (h : f.forest.length%2=0) : ¬singleton f.forest := by
  rintro ⟨b,e,_⟩
  simp [e] at h

/-- A sign-reversing bijection for all set partitions into colored combs.
The unpaired objects are the single combs with unrestricted leaf or
nonmaximal root color, each with positive sign. -/
def cancellation (n k : ℕ) : EvenBlocks n k ≃ OddMoving n k where
  toFun f := ⟨pairForest f.val, by
    have h := even_moves f.property
    have eq := pair_parity h
    rw [f.property,Nat.zero_add] at eq
    exact ⟨eq,pair_moving h⟩⟩
  invFun f := ⟨pairForest f.val, by
    have eq := pair_parity f.property.2
    rw [f.property.1] at eq
    omega⟩
  left_inv f := Subtype.ext (pair_pair f.val)
  right_inv f := Subtype.ext (pair_pair f.val)

end ColoredComb
end

section
namespace ColoredComb
open Finset
variable {n k : ℕ}

def treePool (n k : ℕ) : ℕ → Finset (Tree n k)
  | 0 => ∅
  | d+1 => (univ.image Tree.leaf) ∪
      (univ ×ˢ (treePool n k d ×ˢ treePool n k d)).image (fun x => .node x.1 x.2.1 x.2.2)

theorem Tree.leaves_pos (t : Tree n k) : 0<t.leaves.length := by
  cases t with
  | leaf a => exact Nat.zero_lt_one
  | node c l r =>
    have := l.first_mem
    have := List.length_pos_of_mem this
    simpa only [Tree.leaves,List.length_append] using Nat.add_pos_left this r.leaves.length

theorem mem_treePool (d : ℕ) (t : Tree n k) (h : t.leaves.length≤d) : t∈treePool n k d := by
  induction d generalizing t with
  | zero => have := t.leaves_pos; omega
  | succ d ih =>
    rw [treePool,mem_union]
    cases t with
    | leaf a => exact Or.inl (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
    | node c l r =>
      simp only [Tree.leaves,List.length_append] at h
      have hl := l.leaves_pos
      have hr := r.leaves_pos
      exact Or.inr (mem_image.mpr ⟨(c,l,r),mem_product.mpr ⟨mem_univ _,mem_product.mpr
        ⟨ih l (by omega),ih r (by omega)⟩⟩,rfl⟩)

def forestPool (s : Finset (Tree n k)) : ℕ → Finset (Forest n k)
  | 0 => {[]}
  | d+1 => insert [] ((s ×ˢ forestPool s d).image (fun x => x.1::x.2))

theorem mem_forestPool (d : ℕ) {s : Finset (Tree n k)} (f : Forest n k)
    (size : f.length≤d) (ok : ∀ a∈f,a∈s) : f∈forestPool s d := by
  induction d generalizing f with
  | zero => have e : f=[] := List.length_eq_zero_iff.mp (by omega); simp [e,forestPool]
  | succ d ih =>
    cases f with
    | nil => simp [forestPool]
    | cons a f =>
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨(a,f),mem_product.mpr ⟨ok _ List.mem_cons_self,ih f
        (by simpa using size) (fun _ hx => ok _ (List.mem_cons_of_mem _ hx))⟩,rfl⟩

theorem forest_bounds (f : Forest n k) :
    f.length ≤ (labels f).length ∧ ∀ t∈f,t.leaves.length≤(labels f).length := by
  induction f with
  | nil => simp [labels]
  | cons t f ih =>
    have h := t.leaves_pos
    have e : (labels (t::f)).length=t.leaves.length+(labels f).length := List.length_append
    rw [e,List.length_cons]
    constructor
    · have := ih.1; omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      · have := ih.2 _ ha; omega

instance (n k) : Finite (Decorated n k) := by
  let u := forestPool (treePool n k n) n
  let embed (f : Decorated n k) : u := ⟨f.forest,by
    have e : (labels f.forest).length=n := by simpa using f.support.length_eq
    have h := forest_bounds f.forest
    exact mem_forestPool _ _ (h.1.trans_eq e) (fun t ht => mem_treePool _ _ ((h.2 t ht).trans_eq e))⟩
  exact Finite.of_injective embed (fun a b h => Decorated.ext (congrArg Subtype.val h))

/-- A normalized comb on all n distinct labels. -/
structure Allowed (n k : ℕ) where
  tree : Tree n k
  valid : tree.valid
  allowed : tree.admissible
  support : tree.leaves.Perm (List.ofFn (fun i : Fin n => i))

@[ext] theorem Allowed.ext {a b : Allowed n k} (e : a.tree=b.tree) : a=b := by cases a; cases b; congr

def fromTree (a : Allowed n k) : Decorated n k where
  forest := [a.tree]
  nonempty := by simp
  trees := by
    intro t ht
    obtain rfl : t=a.tree := by simpa using ht
    exact a.valid
  decreasing := by simp [ordered]
  support := by simpa [labels] using a.support

theorem single_fromTree (a : Allowed n k) : singleton (fromTree a).forest := ⟨a.tree,rfl,a.allowed⟩

noncomputable def fromSingleton (f : {f : Decorated n k // singleton f.forest}) : Allowed n k := by
    let t := f.property.choose
    have e := f.property.choose_spec.1
    exact ⟨t,f.val.trees t (by rw [e]; exact List.mem_cons_self),f.property.choose_spec.2,
      by
        have H := f.val.support
        rw [e] at H
        simpa only [labels,List.flatMap_cons,List.flatMap_nil,List.append_nil] using H⟩

noncomputable def singletonTrees (n k) : Allowed n k ≃ {f : Decorated n k // singleton f.forest} where
  toFun a := ⟨fromTree a,single_fromTree a⟩
  invFun := fromSingleton
  right_inv f := Subtype.ext (Decorated.ext f.property.choose_spec.1.symm)
  left_inv a := by
    apply Allowed.ext
    exact (List.cons.inj (single_fromTree a).choose_spec.1).1.symm

abbrev OddBlocks (n k : ℕ) := {f : Decorated n k // f.forest.length%2=1}

noncomputable def partitionOdd (n k) : Allowed n k ⊕ OddMoving n k ≃ OddBlocks n k := by
  classical
  let single := singletonTrees n k
  refine {
    toFun := fun x => match x with
      | .inl a => ⟨fromTree a,rfl⟩
      | .inr f => ⟨f.val,f.property.1⟩
    invFun := fun f => if h : singleton f.val.forest then .inl (single.symm ⟨f.val,h⟩)
      else .inr ⟨f.val,f.property,h⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro (a|f)
    · simp only [single_fromTree,dif_pos]
      exact congrArg Sum.inl (single.left_inv a)
    · simp only [f.property.2,dif_neg]; rfl
  · intro f
    by_cases h : singleton f.val.forest
    · simp only [h,dif_pos]
      exact Subtype.ext (congrArg (fun x : {z : Decorated n k // singleton z.forest} => x.val) (single.right_inv ⟨f.val,h⟩))
    · simp only [h,dif_neg]; rfl

instance (n k : ℕ) : Finite (Allowed n k) :=
  Finite.of_injective _ (singletonTrees n k).injective

/-- In every label and color count, the number of root-restricted combs
equals the signed sum over set partitions decorated by arbitrary combs. -/
theorem signed_count (n k : ℕ) :
    Nat.card (OddBlocks n k) = Nat.card (Allowed n k) + Nat.card (EvenBlocks n k) := by
  calc
    _ = Nat.card (Allowed n k ⊕ OddMoving n k) := Nat.card_congr (partitionOdd n k).symm
    _ = _ := by rw [Nat.card_sum,Nat.card_congr (cancellation n k).symm]

end ColoredComb
end

section
namespace ColoredComb.Poset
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
end ColoredComb.Poset
end

section
namespace ColoredComb.Poset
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
  · funext b t; simp [Part.compose,Part.one,fiberSum,Finset.sum_filter]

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

instance {n r} : Fintype (Weighted n r) := inferInstanceAs (Fintype (Sigma _))

instance {n r} : DecidableLE (Weighted n r) := Classical.decRel _
instance {n r} : DecidableLT (Weighted n r) := Classical.decRel _

instance {n r} : LocallyFiniteOrder (Weighted n r) := Fintype.toLocallyFiniteOrder

theorem coarsening_count {n j k r} (p : Part n j r) :
    ((univ : Finset (Part n k r)).filter (fun q => p.asWeighted≤q.asWeighted)).card =
    Fintype.card (Part j k r) := by
  classical
  have e : (univ.filter (fun q : Part n k r => p.asWeighted≤q.asWeighted)) =
      univ.image (fun s : Part j k r => p.compose s) := by
    ext q
    simp only [mem_filter,mem_univ,true_and,mem_image,exists_true_left]
    rfl
  rw [e,card_image_of_injective _ p.compose_injective,card_univ]

end
end ColoredComb.Poset
end

section
namespace ColoredComb.Two
open Finset ColoredComb.Poset
open scoped Classical

/-- The vertices of the actual weighted-partition poset on two labels
after its minimum is removed. -/
abbrev Vertex (r : ℕ) := {p : Weighted 2 r // p≠⊥}

def oneBlock {r : ℕ} (c : Fin r) : Part 2 1 r where
  block := fun _ => 0
  onto := fun i => ⟨0,Subsingleton.elim _ _⟩
  ordered := by intro i x h; exact False.elim (Fin.not_lt_zero _ h)
  wt := fun _ j => if j=c then 1 else 0
  total := by intro b; obtain rfl : b=0 := Subsingleton.elim _ _; simp

theorem oneBlock_proper {r : ℕ} (c : Fin r) : (oneBlock c).asWeighted≠⊥ := by
  intro h
  exact (by decide : (1:ℕ)≠2) (congrArg (fun x : Weighted 2 r => x.1.val) h)

def vertex {r : ℕ} (c : Fin r) : Vertex r := ⟨(oneBlock c).asWeighted,oneBlock_proper c⟩

theorem oneBlock_inj {r} : Function.Injective (@oneBlock r) := by
  intro a b h
  have e := congrArg (fun p : Part 2 1 r => p.wt 0 a) h
  simpa [oneBlock] using e

theorem vertex_inj {r} : Function.Injective (@vertex r) := by
  intro a b e
  have h := congrArg Subtype.val e
  exact oneBlock_inj (eq_of_heq (Sigma.mk.inj h).2)

theorem sum_one {r} (w : Fin r → ℕ) (h : ∑ i,w i=1) :
    ∃ c,∀ i,w i=if i=c then 1 else 0 := by
  classical
  obtain ⟨c,hc⟩ : ∃ c,w c≠0 := by
    by_contra! H
    simp [H] at h
  have sum := sum_erase_add univ w (mem_univ c)
  rw [h] at sum
  have eq : w c=1 := by omega
  have zero : ∑ i∈univ.erase c,w i=0 := by omega
  exact ⟨c,fun i => by
    split_ifs with e
    · simpa [e] using eq
    · have hle := single_le_sum (fun i (_ : i∈univ.erase c) => Nat.zero_le (w i)) (mem_erase_of_ne_of_mem e (mem_univ i))
      omega⟩

theorem vertex_surj {r} : Function.Surjective (@vertex r) := by
  rintro ⟨⟨⟨q,hq⟩,p⟩,proper⟩
  interval_cases q
  · exact Fin.elim0 (p.block 0)
  · have B : p.block=fun _ => 0 := funext (fun _ => Subsingleton.elim _ _)
    have s := p.total 0
    simp [B] at s
    obtain ⟨c,e⟩ := sum_one _ (show ∑ i,p.wt 0 i=1 by omega)
    have E : p=oneBlock c := by
      apply ColoredComb.Poset.Part.ext
      · exact B
      · funext i j
        obtain rfl : i=0 := Subsingleton.elim _ _
        exact e j
    subst p
    exact ⟨c,rfl⟩
  · exact False.elim (proper (by rw [p.unique_top_level]; rfl))

def colors (r : ℕ) : Fin r ≃ Vertex r := Equiv.ofBijective vertex ⟨vertex_inj,vertex_surj⟩

/-- The order complex has just vertices and no edges. -/
theorem vertex_le_iff {r} (x y : Vertex r) : x.val≤y.val ↔ x=y := by
  obtain ⟨i,rfl⟩ := vertex_surj x
  obtain ⟨j,rfl⟩ := vertex_surj y
  constructor
  · rintro ⟨p,h⟩
    change ColoredComb.Poset.Part 1 1 r at p
    change (oneBlock i).compose p=oneBlock j at h
    rw [p.unique_top_level,(oneBlock i).compose_one] at h
    rw [oneBlock_inj h]
  · intro e
    rw [e]

variable (F : Type*) [Field F]

/-- Augmentation coboundary from degree −1 to degree zero. -/
def augmentation (k : ℕ) : F →ₗ[F] (Vertex (k+1) → F) where
  toFun a := fun _ => a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- With no edges all zero-cochains are cocycles. Reduced degree-zero
cohomology quotients them by the image of the augmentation coboundary. -/
abbrev ReducedZero (k : ℕ) := (Vertex (k+1) → F) ⧸ LinearMap.range (augmentation F k)

def differences (k : ℕ) : (Vertex (k+1) → F) →ₗ[F] (Fin k → F) where
  toFun f i := f (vertex i.castSucc)-f (vertex (Fin.last k))
  map_add' a b := by
    funext i
    simp only [Pi.add_apply]
    abel
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,mul_sub,RingHom.id_apply]

theorem differences_surj (k : ℕ) : Function.Surjective (differences F k) := by
  intro f
  let u := Fin.lastCases (motive:=fun _ : Fin (k+1) => F) 0 f
  refine ⟨fun v => u ((colors _).symm v),?_⟩
  funext i
  change u ((colors _).symm (colors _ i.castSucc))-u ((colors _).symm (colors _ (Fin.last k)))=f i
  simp [u]

theorem constants_ker (k : ℕ) : LinearMap.range (augmentation F k) = LinearMap.ker (differences F k) := by
  ext f
  constructor
  · rintro ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (funext (fun i => sub_self a))
  · intro h
    refine ⟨f (vertex (Fin.last k)),funext ?_⟩
    intro v
    obtain ⟨c,rfl⟩ := vertex_surj v
    refine Fin.lastCases ?_ (fun i => ?_) c
    · rfl
    · exact (sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp h) i)).symm

def coordinates (k : ℕ) : ReducedZero F k ≃ₗ[F] (Fin k → F) :=
  (Submodule.quotEquivOfEq _ _ (constants_ker F k)).trans
    ((differences F k).quotKerEquivOfSurjective (differences_surj F k))

/-- The postorder chain for the two-leaf tree of color i is its single merge vertex. -/
def combClass (k : ℕ) (i : Fin k) : ReducedZero F k :=
  (LinearMap.range (augmentation F k)).mkQ (fun v => if v=vertex i.castSucc then 1 else 0)

theorem coordinates_class (k : ℕ) (i : Fin k) :
    coordinates F k (combClass F k i) = Pi.basisFun F (Fin k) i := by
  classical
  funext j
  change (if vertex j.castSucc=vertex i.castSucc then (1:F) else 0)-
    (if vertex (Fin.last k)=vertex i.castSucc then 1 else 0) = _
  have ne : vertex (Fin.last k)≠vertex i.castSucc := vertex_inj.ne (Fin.ne_of_gt i.castSucc_lt_last)
  simp [ne,vertex_inj.eq_iff,Pi.basisFun_apply,Pi.single_apply,eq_comm]

/-- Over each field and for any positive number of colors, the actual merge
classes avoiding the largest color form a basis in the two-label case. -/
theorem basis_two_labels (k : ℕ) : ∃ b : Module.Basis (Fin k) F (ReducedZero F k),
    ∀ i,b i=combClass F k i := by
  refine ⟨(Pi.basisFun F (Fin k)).map (coordinates F k).symm,fun i => ?_⟩
  apply (coordinates F k).injective
  simp [coordinates_class]

end ColoredComb.Two
end

section
namespace ColoredComb.Two
variable {k : ℕ}

def twoTree (i : Fin k) : Allowed 2 k where
  tree := .node i.castSucc (.leaf 0) (.leaf 1)
  valid := ⟨trivial,trivial,by change (0:Fin 2)<1; decide,trivial⟩
  allowed := i.castSucc_lt_last
  support := by change ([0,1] : List (Fin 2)).Perm (List.ofFn (fun i : Fin 2 => i)); decide

theorem leaf_of_one {n k} (t : Tree n k) (h : t.leaves.length=1) : ∃ x,t=.leaf x := by
  cases t with
  | leaf x => exact ⟨x,rfl⟩
  | node c l r =>
    have := l.leaves_pos
    have := r.leaves_pos
    simp only [Tree.leaves,List.length_append] at h
    omega

theorem twoTree_surj : Function.Surjective (@twoTree k) := by
  intro a
  have length : a.tree.leaves.length=2 := by simpa using a.support.length_eq
  obtain ⟨t,valid,admissible,support⟩ := a
  change t.leaves.length=2 at length
  cases t with
  | leaf x => simp [Tree.leaves] at length
  | node c l r =>
    simp only [Tree.leaves,List.length_append] at length
    have := l.leaves_pos
    have := r.leaves_pos
    obtain ⟨x,rfl⟩ := leaf_of_one l (by omega)
    obtain ⟨y,rfl⟩ := leaf_of_one r (by omega)
    have lt : x<y := valid.2.2.1
    have hx : x=0 := Fin.ext (by have := x.isLt; have := y.isLt; change x.val<y.val at lt; omega)
    have hy : y=1 := Fin.ext (by have := x.isLt; have := y.isLt; change x.val<y.val at lt; omega)
    have hc : c.val<k := admissible
    exact ⟨⟨c.val,hc⟩,Allowed.ext (by subst x; subst y; rfl)⟩

def twoTrees (k : ℕ) : Fin k ≃ Allowed 2 k := Equiv.ofBijective twoTree
  ⟨fun a b e => Fin.castSucc_inj.mp (Tree.node.inj (congrArg Allowed.tree e)).1,twoTree_surj⟩

/-- The basis is indexed by all and only the normalized admissible two-leaf
trees. Its class is the indicator of the single merge in postorder. -/
theorem two_leaf_comb_basis (F : Type*) [Field F] (k : ℕ) :
    ∃ b : Module.Basis (Allowed 2 k) F (ReducedZero F k), ∀ i,b (twoTree i)=combClass F k i := by
  obtain ⟨b,h⟩ := basis_two_labels F k
  refine ⟨b.reindex (twoTrees k),fun i => ?_⟩
  change (b.reindex (twoTrees k)) ((twoTrees k) i)=_
  simpa using h i

end ColoredComb.Two
end
