module

public import SolvedProblems.MultiweightedPartitions
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sym.Card

@[expose] public section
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
