module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Shevelev.Permanent
open Finset Matrix
noncomputable section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Rows can be carried to each other by paired row and column permutations
which preserve each matrix entry. -/
def RowTransitive (M : Matrix ι ι R) : Prop :=
  ∀ x y : ι, ∃ ρ κ : Equiv.Perm ι, ρ x=y ∧ ∀ a b, M (ρ a) (κ b)=M a b

def remaining (M : Matrix ι ι R) (p : Equiv.Perm ι) (s : Finset ι) : R :=
  ∏ j ∈ sᶜ, M (p j) j

/-- One translated column in a nonempty chosen set is distinguished. Its row
is recorded. The exponent drops by one to factor out the common t. -/
def marked (M : Matrix ι ι R) (t : R) (s : Finset ι) (r : ι) : R :=
  if h : s.Nonempty then ∑ p : Equiv.Perm ι,
    if p h.choose=r then t^(s.card-1) * remaining M p s else 0 else 0

def markedTotal (M : Matrix ι ι R) (t : R) (r : ι) : R :=
  ∑ s : Finset ι, marked M t s r

/-- A relabelling carries all unused columns to unused columns. A swap
within that set sends its old distinguished column to its new distinguished
column while keeping every original matrix factor fixed. -/
theorem marked_map (M : Matrix ι ι R) (t : R) (s : Finset ι) (r : ι)
    (ρ κ : Equiv.Perm ι) (inv : ∀ a b, M (ρ a) (κ b)=M a b) :
    marked M t (s.map κ.toEmbedding) (ρ r) = marked M t s r := by
  classical
  by_cases h : s.Nonempty
  · let u := s.map κ.toEmbedding
    let j := h.choose
    have jmem : j∈s := h.choose_spec
    have hu : u.Nonempty := h.map
    let k := hu.choose
    have kmem : k∈u := hu.choose_spec
    let δ := κ.trans (Equiv.swap (κ j) k)
    have distinguished : δ j=k := Equiv.swap_apply_left ..
    have fixed (x) (hx : x∉s) : δ x = κ x := by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact κ.injective.ne (fun e => hx (e ▸ jmem))
      · intro eq
        apply hx
        have mem : κ x∈u := eq ▸ kmem
        simpa [u] using mem
    have complements : uᶜ=sᶜ.map κ.toEmbedding := by
      ext x
      obtain ⟨y,rfl⟩ := κ.surjective x
      simp [u]
    let change := δ.equivCongr ρ
    have w (p : Equiv.Perm ι) : remaining M (change p) u = remaining M p s := by
      rw [remaining,remaining,complements,Finset.prod_map]
      apply Finset.prod_congr rfl
      intro x hx
      have eq : δ.symm (κ x)=x := δ.symm_apply_eq.mpr (fixed x (Finset.mem_compl.mp hx)).symm
      change M (ρ (p (δ.symm (κ x)))) (κ x) = _
      rw [eq,inv]
    change marked M t u (ρ r) = _
    simp only [marked,dite_eq_left hu,dite_eq_left h]
    rw [←Equiv.sum_comp change]
    apply Finset.sum_congr rfl
    intro p _
    have eq : change p k = ρ (p j) := by
      change ρ (p (δ.symm k))=_
      rw [← distinguished,δ.symm_apply_apply]
    change (if change p k=ρ r then _ else _) = (if p j=r then _ else _)
    rw [eq]
    simp only [ρ.injective.eq_iff,w,show u.card=s.card from card_map _]
  · have zero : s=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [zero,marked]

theorem marked_constant {M : Matrix ι ι R} (h : RowTransitive M) (t : R) (x y : ι) :
    markedTotal M t x = markedTotal M t y := by
  obtain ⟨ρ,κ,e,inv⟩ := h x y
  rw [←e]
  unfold markedTotal
  rw [←Equiv.sum_comp (Equiv.finsetCongr κ) (fun s => marked M t s (ρ x))]
  exact Finset.sum_congr rfl fun s _ => (marked_map M t s x ρ κ inv).symm

end
end Shevelev.Permanent
