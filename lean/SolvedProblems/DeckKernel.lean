module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace DeckKernel
open Finset
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Entry in card j at vertex x, counting the surviving neighbors of x. -/
def cardEntry (x j : V) : ℝ := if x=j then 0 else ((G.neighborFinset x).erase j).card

def test (f : V → ℝ) (j : V) := ∑ x, cardEntry G x j*f x
def weight (f : V → ℝ) := ∑ x, (G.degree x:ℝ)*f x
def signless (f : V → ℝ) (j : V) :=
  (G.degree j:ℝ)*f j + ∑ x ∈ G.neighborFinset j, f x

theorem entry_formula (x j : V) : cardEntry G x j =
    (G.degree x:ℝ) - (if x=j then (G.degree x:ℝ) else 0) - (if G.Adj j x then 1 else 0) := by
  by_cases e : x=j
  · subst x
    simp [cardEntry]
  · by_cases edge : G.Adj j x
    · have mem : j ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr edge.symm
      have hc := Finset.card_erase_add_one mem
      have cast : ((((G.neighborFinset x).erase j).card:ℕ):ℝ)+1 = (G.degree x:ℝ) := by
        exact_mod_cast hc
      simp [cardEntry,e,edge]
      linarith
    · have mem : j ∉ G.neighborFinset x := fun h => edge ((G.mem_neighborFinset _ _).mp h).symm
      simp [cardEntry,e,edge,Finset.erase_eq_of_notMem mem]

theorem transpose_formula (f : V → ℝ) (j : V) : test G f j = weight G f - signless G f j := by
  classical
  have ns : G.neighborFinset j = univ.filter (G.Adj j) := by ext; simp
  simp only [test,entry_formula,sub_mul,sum_sub_distrib,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,weight,signless,ns,Finset.sum_filter]
  ring

omit [DecidableEq V] in
theorem sum_neighbors (f : V → ℝ) : (∑ j, ∑ x ∈ G.neighborFinset j, f x) = weight G f := by
  classical
  have ns (j : V) : G.neighborFinset j = univ.filter (G.Adj j) := by ext; simp
  simp only [ns,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ j, if G.Adj j x then f x else 0) = _
  simp_rw [show ∀ j, G.Adj j x ↔ G.Adj x j from fun j => G.adj_comm j x]
  rw [← Finset.sum_filter,← ns]
  simp

omit [DecidableEq V] in
theorem sum_signless (f : V → ℝ) : ∑ j, signless G f j = 2*weight G f := by
  simp only [signless,Finset.sum_add_distrib,sum_neighbors,weight]
  ring

theorem kernel_signless (hn : 2 < Fintype.card V) (f : V → ℝ) :
    (∀ j, test G f j = 0) ↔ ∀ j, signless G f j = 0 := by
  have nn : (2:ℝ) < Fintype.card V := by exact_mod_cast hn
  constructor
  · intro h
    have hz (j) : signless G f j = weight G f := by have := h j; rw [transpose_formula] at this; linarith
    have sums := sum_signless G f
    simp only [hz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sums
    have prod : ((Fintype.card V:ℝ)-2)*weight G f = 0 := by linarith
    have eq := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr nn.ne')
    exact fun j => (hz j).trans eq
  · intro h j
    have sums := sum_signless G f
    simp only [h,Finset.sum_const_zero] at sums
    rw [transpose_formula,h,sub_zero]
    linarith

omit [DecidableEq V] in
theorem expand_degree (f : V → ℝ) (j : V) : (G.degree j:ℝ)*f j = ∑ _ ∈ G.neighborFinset j, f j := by
  simp

omit [DecidableEq V] in
theorem edge_kernel (f : V → ℝ) : (∀ j, signless G f j = 0) ↔
    ∀ ⦃x y⦄, G.Adj x y → f x = -f y := by
  classical
  have expand (j) : signless G f j = ∑ x ∈ G.neighborFinset j, (f j+f x) := by
    simp only [signless,expand_degree,Finset.sum_add_distrib]
  constructor
  · intro h
    have zero : ∑ j, ∑ x ∈ G.neighborFinset j, (f j+f x)^2 = 0 := by
      have localEq (j) : ∑ x ∈ G.neighborFinset j, (f j+f x)^2 =
          2*f j*signless G f j - (G.degree j:ℝ)*(f j)^2 +
          ∑ x ∈ G.neighborFinset j, (f x)^2 := by
        rw [expand,expand_degree G (fun i => (f i)^2),Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      simp only [localEq,h,mul_zero,zero_sub,sum_add_distrib,sum_neg_distrib,sum_neighbors,weight]
      ring
    intro x y e
    have row := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp zero x (mem_univ _)
    have cell := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp row y ((G.mem_neighborFinset _ _).mpr e)
    linarith [sq_eq_zero_iff.mp cell]
  · intro h j
    rw [expand]
    apply sum_eq_zero
    intro i hi
    rw [h ((G.mem_neighborFinset _ _).mp hi),neg_add_cancel]

end
end DeckKernel
