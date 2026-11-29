module

public import SolvedProblems.MultiweightedPartitions
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Preorder.Finite

@[expose] public section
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
