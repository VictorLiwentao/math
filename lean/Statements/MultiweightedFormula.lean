module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.Max
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

section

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

end

section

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
end Multiweighted

end

section

namespace Multiweighted
open Finset
noncomputable section

abbrev Weights (r m : ℕ) := {w : Fin r→ℕ // ∑ i,w i=m}

def compositions (r m : ℕ) : Weights r m ≃ Sym (Fin r) m where
  toFun w := ⟨∑ i,Multiset.replicate (w.1 i) i,by simp [Multiset.card_sum,w.2]⟩
  invFun a := ⟨fun i => a.1.count i,(Multiset.sum_count_eq_card (fun i (_ : i∈a.1) => mem_univ i)).trans a.2⟩
  left_inv w := by ext i; simp [Multiset.count_sum',Multiset.count_replicate]
  right_inv a := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro i; simp [Multiset.count_sum',Multiset.count_replicate]

instance (r m) : Fintype (Weights r m) := Fintype.ofEquiv _ (compositions r m).symm

theorem compositions_count (r m) : Fintype.card (Weights r m)=Nat.multichoose r m :=
  (Fintype.card_congr (compositions r m)).trans (Sym.card_sym_fin_eq_multichoose _ _)

def restOrder {n} (s : Finset (Fin n)) := (sᶜ).orderIsoOfFin rfl

def entry {n} (s : Finset (Fin n)) (i : Fin (sᶜ.card)) : Fin n := (restOrder s i).val

def number {n} (s : Finset (Fin n)) (x : Fin n) (h : x∉s) : Fin sᶜ.card :=
  (restOrder s).symm ⟨x,mem_compl.mpr h⟩

@[simp] theorem entry_not_mem {n} (s : Finset (Fin n)) (i : Fin sᶜ.card) : entry s i∉s :=
  mem_compl.mp (restOrder s i).2

@[simp] theorem entry_number {n} (s : Finset (Fin n)) (x : Fin n) (h : x∉s) : entry s (number s x h)=x := by
  simp [entry,number]

@[simp] theorem number_entry {n} (s : Finset (Fin n)) (i : Fin sᶜ.card) :
    number s (entry s i) (entry_not_mem s i)=i := by
  dsimp [number,entry]; exact (restOrder s).symm_apply_apply i

theorem entry_mono {n} (s : Finset (Fin n)) : StrictMono (entry s) :=
  fun _ _ h => (restOrder s).strictMono h

def fill {n k} (s : Finset (Fin n)) (f : Fin sᶜ.card→Fin k) (x : Fin n) : Fin (k+1) :=
  if h : x∈s then 0 else (f (number s x h)).succ

@[simp] theorem fill_entry {n k} (s : Finset (Fin n)) (f : Fin sᶜ.card→Fin k) (i : Fin sᶜ.card) :
    fill s f (entry s i)=(f i).succ := by simp [fill]

theorem fill_zero {n k} (s : Finset (Fin n)) (f : Fin sᶜ.card→Fin k) (x : Fin n) :
    fill s f x=0 ↔ x∈s := by by_cases h : x∈s <;> simp [fill,h]

theorem zero_fiber {n k} (s : Finset (Fin n)) (f : Fin sᶜ.card→Fin k) :
    univ.filter (fill s f ·=0)=s := by ext x; simp [fill_zero]

theorem other_fiber {n k} (s : Finset (Fin n)) (f : Fin sᶜ.card→Fin k) (b : Fin k) :
    (univ.filter (fill s f ·=b.succ)).card=(univ.filter (f ·=b)).card := by
  let E : Fin sᶜ.card ↪ Fin n := ⟨entry s,(entry_mono s).injective⟩
  have eq : univ.filter (fill s f ·=b.succ)=(univ.filter (f ·=b)).map E := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro h
      have hx : x∉s := fun hxs => (Fin.succ_ne_zero b) (h.symm.trans ((fill_zero s f x).mpr hxs))
      refine ⟨number s x hx,?_,entry_number s x hx⟩
      simpa [fill,hx] using h
    · rintro ⟨y,hy,rfl⟩
      change fill s f (entry s y)=b.succ
      simp [hy]
  rw [eq,card_map]

end
end Multiweighted

end

section

namespace Multiweighted
open Finset
noncomputable section

theorem Part.first_zero {n k r} (p : Part (n+1) (k+1) r) : p.block 0=0 := by
  by_contra h
  obtain ⟨y,hy,_⟩ := p.ordered 0 0 (Fin.pos_iff_ne_zero.mpr h)
  exact (Fin.not_lt_zero y) hy

def prepend {n k r} (s : Finset (Fin (n+1))) (h0 : 0∈s) (w : Weights r (s.card-1))
    (p : Part sᶜ.card k r) : Part (n+1) (k+1) r where
  block := fill s p.block
  wt := Fin.cons w.1 p.wt
  onto b := by
    cases b using Fin.cases with
    | zero => exact ⟨0,(fill_zero s p.block _).mpr h0⟩
    | succ b =>
      obtain ⟨i,hi⟩ := p.onto b
      exact ⟨entry s i,by simp [hi]⟩
  ordered a x h := by
    have hx : x∉s := fun mem => (Fin.not_lt_zero a) (((fill_zero s p.block x).mpr mem) ▸ h)
    let i := number s x hx
    have xeq : entry s i=x := entry_number s x hx
    rw [←xeq,fill_entry] at h
    cases a using Fin.cases with
    | zero =>
      exact ⟨0,Fin.pos_iff_ne_zero.mpr (fun e => hx (e ▸ h0)),(fill_zero s p.block _).mpr h0⟩
    | succ a =>
      obtain ⟨j,hj,eq⟩ := p.ordered a i (by simpa using h)
      exact ⟨entry s j,xeq ▸ entry_mono s hj,by simp [eq]⟩
  total b := by
    cases b using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,zero_fiber,w.2]
      have := card_pos.mpr ⟨0,h0⟩; omega
    | succ b => simp only [Fin.cons_succ,other_fiber,p.total]

def firstBlock {n k r} (p : Part (n+1) (k+1) r) := univ.filter (p.block ·=0)

def after {n k r} (p : Part (n+1) (k+1) r) (s : Finset (Fin (n+1))) (hs : firstBlock p=s)
    (i : Fin sᶜ.card) : Fin k :=
  (p.block (entry s i)).pred (by
    intro z
    have mem : entry s i∈firstBlock p := mem_filter.mpr ⟨mem_univ _,z⟩
    exact entry_not_mem s i (hs ▸ mem))

theorem fill_after {n k r} (p : Part (n+1) (k+1) r) (s : Finset (Fin (n+1))) (hs : firstBlock p=s) :
    fill s (after p s hs)=p.block := by
  funext x
  by_cases hx : x∈s
  · have h := (mem_filter.mp (hs.symm ▸ hx : x∈firstBlock p)).2
    exact ((fill_zero s _ x).mpr hx).trans h.symm
  · have h : p.block (entry s (number s x hx))≠0 := by
      intro e
      apply hx
      rw [←hs]; exact mem_filter.mpr ⟨mem_univ _,by simpa using e⟩
    simp [fill,hx,after,Fin.succ_pred]

def eraseFirst {n k r} (p : Part (n+1) (k+1) r) (s : Finset (Fin (n+1))) (hs : firstBlock p=s) :
    Part sᶜ.card k r where
  block := after p s hs
  wt b := p.wt b.succ
  onto b := by
    obtain ⟨x,hx⟩ := p.onto b.succ
    have hx0 : x∉s := by
      intro h
      have e := (mem_filter.mp (hs.symm ▸ h : x∈firstBlock p)).2
      exact b.succ_ne_zero (hx.symm.trans e)
    refine ⟨number s x hx0,Fin.succ_injective _ ?_⟩
    simpa [after] using hx
  ordered a x h := by
    have e := congrFun (fill_after p s hs) (entry s x)
    rw [fill_entry] at e
    obtain ⟨z,hz,hp⟩ := p.ordered a.succ (entry s x) (e ▸ (Fin.succ_lt_succ_iff.mpr h))
    have zz : z∉s := by
      intro h
      have eq := (mem_filter.mp (hs.symm ▸ h : z∈firstBlock p)).2
      exact a.succ_ne_zero (hp.symm.trans eq)
    refine ⟨number s z zz,(entry_mono s).lt_iff_lt.mp (by simpa using hz),?_⟩
    apply Fin.succ_injective _
    simpa [after] using hp
  total b := by rw [←other_fiber,fill_after]; exact p.total b.succ

def parts_over {n k r} (s : Finset (Fin (n+1))) (h0 : 0∈s) :
    {p : Part (n+1) (k+1) r // firstBlock p=s} ≃ Weights r (s.card-1) × Part sᶜ.card k r where
  toFun v := (⟨v.1.wt 0,by have e := v.1.total 0; change _+1=(firstBlock v.1).card at e; rw [v.2] at e; omega⟩,
    eraseFirst v.1 s v.2)
  invFun w := ⟨prepend s h0 w.1 w.2,zero_fiber _ _⟩
  left_inv v := by
    apply Subtype.ext
    apply Part.ext
    · exact fill_after v.1 s v.2
    · funext b; cases b using Fin.cases <;> rfl
  right_inv := by
    rintro ⟨w,p⟩
    apply Prod.ext
    · rfl
    · apply Part.ext
      · funext i
        apply Fin.succ_injective _
        have eq := congrFun (fill_after (prepend s h0 w p) s (zero_fiber _ _)) (entry s i)
        rw [fill_entry] at eq
        exact eq.trans (fill_entry s p.block i)
      · rfl

end
end Multiweighted

end

section

namespace Multiweighted
open Finset
noncomputable section
open scoped Classical

abbrev RootSet (n : ℕ) := {s : Finset (Fin (n+1)) // (0:Fin (n+1))∈s}

def rootIndex {n} (s : RootSet n) : Fin (n+1) :=
  ⟨s.1.card-1,by have a := card_le_univ s.1; simp only [Fintype.card_fin] at a; omega⟩

theorem root_size {n} (s : RootSet n) : s.1.card=(rootIndex s).val+1 := by
  have := card_pos.mpr ⟨0,s.2⟩
  dsimp [rootIndex]; omega

theorem root_index_count {n} (i : Fin (n+1)) : Fintype.card {s : RootSet n // rootIndex s=i}=n.choose i := by
  let f := (univ.powersetCard (i.val+1) : Finset (Finset (Fin (n+1)))).filter ({0} ⊆ ·)
  have eq : ∀ s : Finset (Fin (n+1)), s∈f ↔ (0∈s ∧ s.card=i.val+1) := by
    simp [f,and_comm]
  let e : {s : RootSet n // rootIndex s=i} ≃ ↥f :=
    { toFun := fun x => ⟨x.1.1,(eq _).mpr ⟨x.1.2,(root_size _).trans (congrArg (fun j : Fin (n+1) => j.val+1) x.2)⟩⟩
      invFun := fun y => ⟨⟨y.1,((eq _).mp y.2).1⟩,Fin.ext (by dsimp [rootIndex]; rw [((eq _).mp y.2).2]; omega)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]
  simpa [f] using card_filter_powersetCard_subset ({0}:Finset (Fin (n+1))) univ (i.val+1) (subset_univ _) (by simp)

def rootSet {n k r} (p : Part (n+1) (k+1) r) : RootSet n := ⟨firstBlock p,by simp [firstBlock,p.first_zero]⟩

theorem count_at_root {n k r} (s : RootSet n) :
    Fintype.card {p : Part (n+1) (k+1) r // rootSet p=s} =
      Nat.multichoose r (rootIndex s).val * Fintype.card (Part (n-(rootIndex s).val) k r) := by
  have e : {p : Part (n+1) (k+1) r // rootSet p=s} ≃ {p : Part (n+1) (k+1) r // firstBlock p=s.val} :=
    Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
  rw [Fintype.card_congr e,Fintype.card_congr (parts_over s.1 s.2),Fintype.card_prod,compositions_count]
  have sz := root_size s
  have cp : s.1ᶜ.card = n-(rootIndex s).val := by rw [card_compl,Fintype.card_fin,sz]; omega
  rw [cp,sz,Nat.add_sub_cancel]

theorem partition_count (n k r : ℕ) : Fintype.card (Part (n+1) (k+1) r) =
    ∑ j : Fin (n+1), n.choose j * Nat.multichoose r j * Fintype.card (Part (n-j.val) k r) := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (@rootSet n k r)),Fintype.card_sigma]
  simp_rw [count_at_root]
  let e := Equiv.sigmaFiberEquiv (@rootIndex n)
  rw [←Fintype.sum_equiv e _ (fun s : RootSet n => Nat.multichoose r (rootIndex s).val *
      Fintype.card (Part (n-(rootIndex s).val) k r)) (fun _ => rfl),Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  have sub (x : {s : RootSet n // rootIndex s=j}) : rootIndex ((e ⟨j,x⟩))=j := x.2
  simp only [sub,sum_const,card_univ,root_index_count,nsmul_eq_mul]
  simp [mul_assoc]

end
end Multiweighted

end

section

namespace Multiweighted
open Finset IncidenceAlgebra
noncomputable section
open scoped Classical

/-- Whitney sum at block-count k in the actual weighted partition poset. -/
def whitney (n k r : ℕ) : ℚ := ∑ p : Part n k r, mu ℚ (⊥ : Weighted n r) p.asWeighted

theorem mobius_below {n r} (q : Weighted n r) :
    (∑ p : Weighted n r, if p≤q then mu ℚ (⊥ : Weighted n r) p else 0) =
      if (⊥ : Weighted n r)=q then 1 else 0 := by
  classical
  rw [←sum_filter]
  have e : univ.filter (·≤q)=Icc (⊥ : Weighted n r) q := by ext; simp
  rw [e]; exact sum_Icc_mu_right _ _

instance {n r} : Unique (Part n n r) where
  default := Part.one n r
  uniq p := p.unique_top_level

theorem bottom_at_level (n k r : ℕ) :
    (∑ q : Part n k r, if (⊥ : Weighted n r)=q.asWeighted then (1:ℚ) else 0) =
      if n=k then 1 else 0 := by
  classical
  by_cases nk : n=k
  · subst k; rw [if_pos rfl,Fintype.sum_unique]
    exact if_pos (show (⊥ : Weighted n r)=(default : Part n n r).asWeighted by
      rw [Part.unique_top_level default]; rfl)
  · rw [if_neg nk]
    apply sum_eq_zero; intro q _
    rw [if_neg]
    exact fun e => nk (congrArg (fun z : Weighted n r => z.1.val) e)

theorem whitney_inverse (n k r : ℕ) :
    (∑ j : Fin (n+1),whitney n j r * Fintype.card (Part j k r)) =
      if n=k then 1 else 0 := by
  classical
  rw [←bottom_at_level n k r]
  simp_rw [←mobius_below]
  rw [sum_comm,Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  unfold whitney
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  have e := congrArg (Nat.cast : ℕ→ℚ) (coarsening_count (k:=k) p)
  calc
    _ = ∑ q ∈ univ.filter (fun q : Part n k r => p.asWeighted≤q.asWeighted),
        mu ℚ (⊥ : Weighted n r) p.asWeighted := by rw [←e]; simp [mul_comm]
    _ = _ := by rw [sum_filter]; rfl

end
end Multiweighted

end

section

namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

abbrev Series := PowerSeries ℚ

/-- Euler operator on the exponential generating series. -/
def euler (p : Series) : Series := X * derivative p

theorem coeff_euler (p : Series) (i : ℕ) : coeff i (euler p) = i*coeff i p := by
  cases i with
  | zero => simp [euler]
  | succ i => rw [euler,coeff_succ_X_mul,coeff_derivative]; push_cast; ring

theorem weighted_convolution (a b : Series) (m k : ℕ) :
    (∑ ij∈antidiagonal m, coeff ij.1 a*((k+ij.2 : ℕ)*coeff ij.2 b)) =
      coeff m (a*(C (k:ℚ)*b+euler b)) := by
  rw [coeff_mul]
  apply sum_congr rfl
  intro ij _
  rw [map_add,coeff_C_mul,coeff_euler]
  push_cast
  ring

/-- A derivative identity which removes the need to assume a series-reversion formula. -/
theorem cancel_derivative (h : Seriesˣ) (k m : ℕ) :
    (m+1 : Series)*(↑h⁻¹ : Series)^(k+1+(m+1))*euler ((h:Series)^(k+1)) =
      -(k+1:Series)*euler ((↑h⁻¹ : Series)^(m+1)) := by
  have inv (n : ℕ) : (↑h⁻¹ : Series)^n*(h:Series)^n=1 := by rw [←mul_pow]; simp
  unfold euler
  rw [derivative_pow,derivative_pow,derivative_inv]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [show k+1+(m+1)=k+(m+2) by omega,pow_add]
  rw [show (m+1:Series)*((↑h⁻¹ : Series)^k*(↑h⁻¹ : Series)^(m+2))*
      (X*((k+1:Series)*(h:Series)^k*derivative h))=
      ((↑h⁻¹ : Series)^k*(h:Series)^k)*((m+1:Series)*(↑h⁻¹ : Series)^(m+2)*X*(k+1:Series)*derivative h) by ring]
  rw [inv,one_mul]
  ring

theorem inverse_coefficient (h : Seriesˣ) (m k : ℕ) :
    (∑ ij∈antidiagonal m, coeff ij.1 ((↑h⁻¹:Series)^(k+1+m))*
      (((k+1+ij.2:ℕ):ℚ)*coeff ij.2 ((h:Series)^(k+1)))) = if m=0 then k+1 else 0 := by
  have inv (n : ℕ) : (↑h⁻¹ : Series)^n*(h:Series)^n=1 := by rw [←mul_pow]; simp
  have poweq (d : ℕ) : (↑h⁻¹ : Series)^(k+1+d)*(h:Series)^(k+1)=(↑h⁻¹ : Series)^d := by
    rw [Nat.add_comm,pow_add,mul_assoc,inv,mul_one]
  rw [weighted_convolution,mul_add,←mul_assoc]
  rw [show (↑h⁻¹ : Series)^(k+1+m)*C ((k+1 : ℕ):ℚ)*(h:Series)^(k+1) =
      C ((k+1 : ℕ):ℚ)*((↑h⁻¹ : Series)^(k+1+m)*(h:Series)^(k+1)) by ring,poweq,map_add,coeff_C_mul]
  cases m with
  | zero => simp [coeff_mul,euler]
  | succ m =>
    have eq := congrArg (coeff (m+1) (R:=ℚ)) (cancel_derivative h k m)
    rw [show (m+1:Series)*(↑h⁻¹ : Series)^(k+1+(m+1))*euler ((h:Series)^(k+1))=
      (↑h⁻¹ : Series)^(k+1+(m+1))*euler ((h:Series)^(k+1))*(m+1:Series) by ring] at eq
    simp only [mul_add,add_mul,mul_one,one_mul,map_add,map_neg,coeff_mul_natCast,
      coeff_natCast_mul,neg_mul,coeff_euler,Nat.cast_add,Nat.cast_one] at eq
    simp only [Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one]
    nlinarith only [eq,show (0:ℚ)<m+1 by positivity]

end
end Multiweighted

end

section

namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def fac (n : ℕ) : ℚ := n.factorial
@[simp] theorem fac_ne (n : ℕ) : fac n≠0 := by simp [fac,Nat.factorial_ne_zero]
@[simp] theorem fac_succ (n : ℕ) : fac (n+1)=(n+1)*fac n := by simp [fac,Nat.factorial_succ]

theorem div_sum_terms {ι : Type*} (s : Finset ι) (f : ι → ℚ) (c : ℚ) :
    (∑ i ∈ s,f i)/c = ∑ i ∈ s,f i/c := by simp [div_eq_mul_inv,sum_mul]

def hseries (r : ℕ) : Series := mk fun j => (Nat.multichoose r j:ℚ)/fac (j+1)

def box (r : ℕ) : Series := X*hseries r

theorem h_constant (r) : constantCoeff (hseries r)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply]; simp [hseries,fac]

theorem dbox (r j : ℕ) : coeff j (derivative (box r))=(Nat.multichoose r j:ℚ)/fac j := by
  rw [coeff_derivative,box,coeff_succ_X_mul,hseries,coeff_mk,fac_succ]
  have : (j:ℚ)+1≠0 := by positivity
  field_simp

theorem normalized_power (r n k : ℕ) :
    coeff (n+1) ((box r)^(k+1))/fac (k+1) =
      (∑ j : Fin (n+1),((Nat.multichoose r j:ℚ)/fac j)*
        (coeff (n-j.val) ((box r)^k)/fac k))/(n+1) := by
  have e := congrArg (coeff n (R:=ℚ)) (derivative_pow (box r) (k+1))
  rw [coeff_derivative,show ((k+1:ℕ):Series)*(box r)^(k+1-1)*derivative (box r)=
      ((k+1:ℕ):Series)*(derivative (box r)*(box r)^k) by simp; ring,
    coeff_natCast_mul,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  simp only [dbox,Nat.cast_add,Nat.cast_one] at e
  rw [← Fin.sum_univ_eq_sum_range (fun j => (Nat.multichoose r j:ℚ)/fac j*coeff (n-j) ((box r)^k))] at e
  simp_rw [← mul_div_assoc,←div_sum_terms]
  rw [fac_succ]
  have hn : (n:ℚ)+1≠0 := by positivity
  have hk : (k:ℚ)+1≠0 := by positivity
  simp_rw [div_mul_eq_mul_div] at e
  field_simp
  linear_combination e

theorem card_div_factorial (n k r : ℕ) :
    (Fintype.card (Part n k r):ℚ)/fac n = coeff n ((box r)^k)/fac k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [fac,Fintype.card_unique]
    | succ n =>
      haveI : IsEmpty (Part (n+1) 0 r) := ⟨fun p => (p.block 0).elim0⟩
      simp [coeff_one]
  | succ k ih =>
    cases n with
    | zero =>
      haveI : IsEmpty (Part 0 (k+1) r) := ⟨fun p => by have := p.blocks_le; omega⟩
      simp [coeff_zero_eq_constantCoeff_apply,box]
    | succ n =>
      rw [partition_count,normalized_power]
      push_cast
      simp_rw [← ih]
      rw [div_sum_terms,div_sum_terms]
      apply sum_congr rfl
      intro j _
      have he : (n.choose j:ℚ)*fac j*fac (n-j.val)=fac n := by
        unfold fac
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)
      have hn : (n:ℚ)+1≠0 := by positivity
      rw [fac_succ]
      field_simp
      linear_combination (Nat.multichoose r j:ℚ)*Fintype.card (Part (n-j.val) k r)*he

theorem card_power {n k r : ℕ} (hk : k≤n) : (Fintype.card (Part n k r):ℚ)=
    fac n /fac k * coeff (n-k) ((hseries r)^k) := by
  have e := card_div_factorial n k r
  rw [box,mul_pow,coeff_X_pow_mul'] at e
  simp only [hk,ite_true] at e
  field_simp at e ⊢
  linarith

end
end Multiweighted

end

section

namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

theorem h_is_unit (r) : IsUnit (hseries r) := isUnit_iff_constantCoeff.mpr (by rw [h_constant]; exact isUnit_one)
def hUnit (r : ℕ) : Seriesˣ := (h_is_unit r).unit
@[simp] theorem hUnit_coe (r) : (hUnit r : Series)=hseries r := (h_is_unit r).unit_spec

def candidate (r N j : ℕ) : ℚ := fac N /fac j * coeff (N-j) ((↑(hUnit r)⁻¹:Series)^(N+1))

theorem no_parts {n k r} (lt : n<k) : Fintype.card (Part n k r)=0 := by
  haveI : IsEmpty (Part n k r) := ⟨fun p => (not_lt_of_ge p.blocks_le) lt⟩
  simp

theorem candidate_inverse {N K : ℕ} (r : ℕ) (hk : K≤N) :
    (∑ j∈range (N+1),candidate r N j * Fintype.card (Part (j+1) (K+1) r)) = if N=K then 1 else 0 := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  subst N
  have smaller : (∑ j∈range K,candidate r (K+m) j * Fintype.card (Part (j+1) (K+1) r))=0 := by
    apply sum_eq_zero; intro j hj
    simp [no_parts (r:=r) (Nat.succ_lt_succ (mem_range.mp hj))]
  rw [show K+m+1=K+(m+1) by omega,sum_range_add,smaller,zero_add]
  have inv := inverse_coefficient (hUnit r) m K
  rw [← Nat.sum_antidiagonal_swap,Nat.sum_antidiagonal_eq_sum_range_succ_mk] at inv
  simp only [Prod.swap,Prod.fst,Prod.snd,hUnit_coe] at inv
  calc
    _ = fac (K+m)/fac (K+1) *
          ∑ j∈range (m+1),coeff (m-j) ((↑(hUnit r)⁻¹:Series)^(K+1+m))*
            (((K+1+j:ℕ):ℚ)*coeff j ((hseries r)^(K+1))) := by
      rw [mul_sum]
      apply sum_congr rfl; intro j hj
      rw [card_power (by omega : K+1≤K+j+1),candidate]
      rw [show K+m-(K+j)=m-j by omega,show K+j+1-(K+1)=j by omega,
        show K+m+1=K+1+m by omega,fac_succ (K+j)]
      push_cast
      field_simp
      ring
    _ = _ := by
      rw [inv]
      by_cases h : m=0
      · subst m; simp [fac_succ]; field_simp
      · simp [h,show K+m≠K by omega]

theorem whitney_pos_inverse (N K r : ℕ) :
    (∑ j∈range (N+1),whitney (N+1) (j+1) r * Fintype.card (Part (j+1) (K+1) r)) =
      if N=K then 1 else 0 := by
  have e := whitney_inverse (N+1) (K+1) r
  rw [Fin.sum_univ_succ] at e
  change whitney (N+1) 0 r * Fintype.card (Part 0 (K+1) r) +
    (∑ i : Fin (N+1),whitney (N+1) (i.val+1) r*Fintype.card (Part (i.val+1) (K+1) r)) = _ at e
  rw [no_parts (r:=r) (Nat.zero_lt_succ K),Nat.cast_zero,mul_zero,zero_add] at e
  rw [← Fin.sum_univ_eq_sum_range (fun j => whitney (N+1) (j+1) r * Fintype.card (Part (j+1) (K+1) r))]
  simpa only [Nat.add_left_inj] using e

/-- Explicit inverse of the weighted block-count incidence matrix. -/
theorem whitney_formula (r N j : ℕ) (hj : j≤N) : whitney (N+1) (j+1) r=candidate r N j := by
  suffices ∀ d j, j≤N → N-j=d → whitney (N+1) (j+1) r=candidate r N j by exact this _ _ hj rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j hj hd
    have a := whitney_pos_inverse N j r
    have b := candidate_inverse r hj
    have sub : (∑ i∈range (N+1),(whitney (N+1) (i+1) r-candidate r N i)*
        Fintype.card (Part (i+1) (j+1) r))=0 := by
      simp_rw [sub_mul,sum_sub_distrib,a,b,sub_self]
    rw [sum_eq_single j] at sub
    · simpa [Fintype.card_unique,sub_eq_zero] using sub
    · intro i hi ne
      by_cases e : i<j
      · simp [no_parts (r:=r) (Nat.succ_lt_succ e)]
      · rw [ih (N-i) (by have := mem_range.mp hi; omega) i (by simpa using mem_range.mp hi) rfl]; simp
    · simp [hj]

end
end Multiweighted

end

section

namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

/-- Q for d+2 colors. -/
def denominator (d : ℕ) : Series := ∑ j∈range (d+1), C ((d.choose j:ℚ)/fac (j+1))*X^j

theorem coeff_denominator (d j : ℕ) : coeff j (denominator d)=(d.choose j:ℚ)/fac (j+1) := by
  unfold denominator
  rw [map_sum]
  simp_rw [coeff_C_mul_X_pow]
  by_cases h : j≤d
  · rw [sum_eq_single j]
    · simp
    · intro i _ ne; simp [Ne.symm ne]
    · simp [h]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),Nat.cast_zero,zero_div]
    apply sum_eq_zero; intro i hi
    exact if_neg (by have := mem_range.mp hi; omega)

theorem h_laguerre (d : ℕ) : hseries (d+2)=denominator d*exp ℚ := by
  ext m
  rw [coeff_mul]
  simp only [hseries,coeff_mk,coeff_denominator,coeff_exp,Algebra.algebraMap_self_apply]
  rw [div_eq_iff (fac_ne _),Nat.multichoose_eq,show d+2+m-1=d+(m+1) by omega,Nat.add_choose_eq,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro ij hij
  have e : ij.1+ij.2=m := mem_antidiagonal.mp hij
  have H : ((m+1).choose ij.2:ℚ)*fac ij.2*fac (ij.1+1)=fac (m+1) := by
    have t : m+1-ij.2=ij.1+1 := by omega
    rw [←t]
    unfold fac
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : ij.2≤m+1)
  push_cast
  change (d.choose ij.1:ℚ)*((m+1).choose ij.2:ℚ) =
    ((d.choose ij.1:ℚ)/fac (ij.1+1)*(1/fac ij.2))*fac (m+1)
  field_simp
  linear_combination (d.choose ij.1:ℚ)*H

theorem den_const (d : ℕ) : constantCoeff (denominator d)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_denominator]; simp [fac]

def exponential (x : ℚ) : Series := rescale x (exp ℚ)

theorem exponential_add (x y : ℚ) : exponential x*exponential y=exponential (x+y) :=
  exp_mul_exp_eq_exp_add x y

theorem exponential_pow (x : ℚ) (k : ℕ) : exponential x ^k=exponential (x*k) := by
  induction k with
  | zero => simp [exponential,rescale_zero]
  | succ k ih => rw [pow_succ,ih,exponential_add]; push_cast; congr 1; ring

theorem rescale_exponential (x t : ℚ) : rescale t (exponential x)=exponential (x*t) := by
  exact rescale_rescale _ _ _

def expUnit (x : ℚ) : Seriesˣ where
  val := exponential x
  inv := exponential (-x)
  val_inv := by rw [exponential_add]; simp [exponential,rescale_zero]
  inv_val := by rw [exponential_add]; simp [exponential,rescale_zero]

def denUnit (d : ℕ) : Seriesˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (denominator d)) by rw [den_const]; exact isUnit_one)).unit

@[simp] theorem denUnit_coe (d : ℕ) : (denUnit d : Series)=denominator d := IsUnit.unit_spec _

end
end Multiweighted

end

section

namespace Multiweighted
open Finset
noncomputable section

theorem factor_ordered {n j k r} (p : Part n j r) (q : Part n k r) (g : Fin j→Fin k)
    (fac : g ∘ p.block=q.block) (a : Fin k) (b : Fin j) (lt : a<g b) :
    ∃ i<b, g i=a := by
  let s := univ.filter (p.block ·=b)
  obtain ⟨y,hy⟩ := p.onto b
  have ex : s.Nonempty := ⟨y,by simp [s,hy]⟩
  let x := s.min' ex
  have eq : p.block x=b := (mem_filter.mp (s.min'_mem ex)).2
  have gq (v) : g (p.block v)=q.block v := congrFun fac v
  obtain ⟨z,hz,az⟩ := q.ordered a x (by rw [←gq,eq]; exact lt)
  refine ⟨p.block z,?_,(gq _).trans az⟩
  by_contra! le
  have ne : p.block z≠b := fun h => lt.ne (az.symm.trans ((gq z).symm.trans (congrArg g h)))
  obtain ⟨v,hv,ev⟩ := p.ordered b z (lt_of_le_of_ne le ne.symm)
  exact ((hv.trans hz).not_ge (s.min'_le v (by simp [s,ev])))

theorem refinement_iff {n j k r} (p : Part n j r) (q : Part n k r) :
    p.asWeighted≤q.asWeighted ↔ ∃ g : Fin j→Fin k, g ∘ p.block=q.block ∧
      ∀ b t,fiberSum g b (fun i => p.wt i t)≤q.wt b t := by
  constructor
  · rintro ⟨s,eq⟩
    change Part j k r at s
    change p.compose s=q at eq
    exact ⟨s.block,congrArg Part.block eq,fun b t => by rw [←eq]; exact Nat.le_add_left _ _⟩
  · rintro ⟨g,fac,dom⟩
    let v := fun b t => q.wt b t-fiberSum g b (fun i => p.wt i t)
    have weight (b t) : v b t+fiberSum g b (fun i => p.wt i t)=q.wt b t := Nat.sub_add_cancel (dom b t)
    let s : Part j k r :=
      { block := g
        onto := fun b => by obtain ⟨i,hi⟩ := q.onto b; exact ⟨p.block i,(congrFun fac i).trans hi⟩
        ordered := factor_ordered p q g fac
        wt := v
        total := fun b => by
          have eq := fiber_comp p.block g b (fun _ => (1:ℕ))
          rw [fac,q.fiber_size] at eq
          simp only [p.fiber_size] at eq
          have a : (∑ t,v b t)+(∑ i with g i=b, ∑ t,p.wt i t)=∑ t,q.wt b t := by
            rw [sum_comm,←sum_add_distrib]; exact sum_congr rfl (fun t _ => weight b t)
          unfold fiberSum at eq
          rw [sum_add_distrib,show (∑ i with g i=b,(1:ℕ))=(univ.filter (g ·=b)).card by simp] at eq
          omega }
    exact ⟨s,Part.ext _ _ fac (by funext b t; exact weight b t)⟩

end
end Multiweighted

end

section

namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

theorem h_unit_factors (d) : (h_is_unit (d+2)).unit=expUnit 1*denUnit d := by
  apply Units.ext
  simp [IsUnit.unit_spec,expUnit,exponential,h_laguerre,mul_comm]

/-- Equal-variable characteristic polynomial at x, graded by blocks minus one.
Here N+1 is the size of the underlying label set. -/
def blockPolynomial (r N : ℕ) (x : ℚ) : ℚ :=
  ∑ j : Fin (N+1), whitney (N+1) (j+1) r*x^j.val

/-- The same actual Möbius sum, now graded by the rank N-j. -/
def rankPolynomial (r N : ℕ) (t : ℚ) : ℚ :=
  ∑ j : Fin (N+1), whitney (N+1) (j+1) r*t^(N-j.val)

theorem coeff_exponential (x : ℚ) (i : ℕ) : coeff i (exponential x)=x^i/fac i := by
  simp [exponential,coeff_rescale,coeff_exp,fac,div_eq_mul_inv]

theorem block_coefficient (r N : ℕ) (x : ℚ) :
    blockPolynomial r N x = fac N * coeff N (exponential x*((↑(hUnit r)⁻¹:Series)^(N+1))) := by
  unfold blockPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun j => whitney (N+1) (j+1) r * x^j),coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [whitney_formula r N j (Nat.le_of_lt_succ (mem_range.mp hj)),candidate,coeff_exponential]
  ring

theorem rank_coefficient (r N : ℕ) (t : ℚ) : rankPolynomial r N t =
    fac N * coeff N (exp ℚ*rescale t ((↑(hUnit r)⁻¹:Series)^(N+1))) := by
  unfold rankPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun j => whitney (N+1) (j+1) r * t^(N-j)),coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [whitney_formula r N j (Nat.le_of_lt_succ (mem_range.mp hj)),candidate,coeff_rescale,coeff_exp]
  simp [fac,div_eq_mul_inv]; ring

theorem inverse_power (d n : ℕ) : ((↑(hUnit (d+2))⁻¹:Series)^n) =
    exponential (-(n:ℚ)) * (↑(denUnit d)⁻¹:Series)^n := by
  rw [hUnit,h_unit_factors,mul_inv_rev,Units.val_mul,mul_pow]
  change _*exponential (-1)^n=_
  rw [exponential_pow,neg_one_mul,mul_comm]

/-- The inverse of Q(d) in the formal series ring. -/
theorem den_inverse (d : ℕ) : (↑(denUnit d)⁻¹ : Series)=(denominator d)⁻¹ := by
  have h : constantCoeff (denominator d)≠0 := by rw [den_const]; exact one_ne_zero
  calc
    _ = (↑(denUnit d)⁻¹ : Series) *((denominator d)*(denominator d)⁻¹) := by rw [PowerSeries.mul_inv_cancel _ h,mul_one]
    _ = _ := by rw [←mul_assoc,← denUnit_coe,Units.inv_mul,one_mul]

/-- The stated Lagrange coefficient formula for all numbers d+2 of colors
and all nonempty finite label sets. Arithmetic takes place over the rationals. -/
theorem block_formula (d N : ℕ) (x : ℚ) : blockPolynomial (d+2) N x =
    fac N * coeff N (exponential (x-(N+1:ℚ)) * ((denominator d)⁻¹)^(N+1)) := by
  rw [block_coefficient,inverse_power,←mul_assoc,exponential_add,sub_eq_add_neg,den_inverse]
  push_cast <;> rfl

theorem rank_formula (d N : ℕ) (t : ℚ) : rankPolynomial (d+2) N t =
    fac N * coeff N (exponential (1-(N+1:ℚ)*t) * (rescale t (denominator d))⁻¹^(N+1)) := by
  have hinv : rescale t ((denominator d)⁻¹)=(rescale t (denominator d))⁻¹ := by
    have h : constantCoeff (denominator d)≠0 := by rw [den_const]; exact one_ne_zero
    have h0 : constantCoeff (rescale t (denominator d))≠0 := by
      rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_zero_eq_constantCoeff_apply]; simpa using h
    have u := congrArg (rescale t) (PowerSeries.inv_mul_cancel _ h)
    rw [map_mul,map_one] at u
    calc
      _ = rescale t ((denominator d)⁻¹) * (rescale t (denominator d)*(rescale t (denominator d))⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ h0,mul_one]
      _ = _ := by rw [←mul_assoc,u,one_mul]
  rw [rank_coefficient,inverse_power,map_mul (rescale t),map_pow (rescale t),den_inverse,hinv,rescale_exponential,←mul_assoc]
  have ex : exp ℚ=exponential 1 := by simp [exponential]
  rw [ex,exponential_add]
  push_cast; congr 4; ring

end
end Multiweighted

end
