module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Nat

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
