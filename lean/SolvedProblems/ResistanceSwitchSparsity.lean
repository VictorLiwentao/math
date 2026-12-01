module
public import SolvedProblems.ResistanceSwitchCore
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section
noncomputable section
namespace ResistanceSwitch
open Finset
def count (b : Bool) : ℕ := if b then 1 else 0
theorem count_core_port : ∀h,∑i,count (portC h i)=if h then 8 else 10 := by decide +kernel
theorem count_core_edges : ∀h,∑i,∑j,count (edgeC h i j)=if h then 16 else 10 := by decide +kernel

theorem count_ports (h : Bool) (k : ℕ) : (∑i : Interior k,count (port h i))=(if h then 8 else 10)+2*k := by
  rw [Fintype.sum_sum_type];change (∑ i,count (portC h i))+(∑ _ : Fin k×Bool,count true)=_
  rw [count_core_port];simp [count,Nat.mul_comm]

theorem count_links (h : Bool) (k : ℕ) : (∑i : Interior k,∑j,count (link h i j))=(if h then 16 else 10)+2*k := by
  have core (i : Core) : (∑ j : Interior k,count (link h (.inl i) j))=∑j,count (edgeC h i j) := by
    rw [Fintype.sum_sum_type]
    change (∑ j,count (edgeC h i j))+(∑ _ : Fin k×Bool,(0:ℕ))=_
    simp
  have outer (i : Fin k) (b : Bool) : (∑j : Interior k,count (link h (.inr (i,b)) j))=1 := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    change (∑ _ : Core,(0:ℕ))+(∑j: Fin k,∑c : Bool,count ((i == j) && (b != c)))=1
    have eq (j : Fin k) : (∑c : Bool,count ((i == j) && (b != c)))=if j=i then 1 else 0 := by
      cases b <;> by_cases e:j=i <;> simp [Fintype.sum_bool,count,e,Ne.symm]
    simp_rw [eq];simp

  rw [Fintype.sum_sum_type];simp_rw [core];rw [count_core_edges,Fintype.sum_prod_type];simp [outer,Nat.mul_comm]

theorem edge_count (h : Bool) (k : ℕ) : (network h k).graph.edgeFinset.card=5*(k+5) := by
  let N:=network h k
  let G:=N.graph
  have row (x : Vertex (Interior k)) : G.degree x=∑ y,count (joined N x y) := by
    calc
      G.degree x=∑y,if G.Adj x y then 1 else 0 := by simpa only [Nat.cast_id] using G.degree_eq_sum_if_adj (R:=ℕ) x
      _=_ := by
        apply sum_congr rfl;intro y _
        by_cases e:joined N x y=true
        · have a:G.Adj x y:=e;simp [a,count,e]
        · have a:¬G.Adj x y:=e;simp [a,count,e]
  have term (b : Bool) : G.degree (.inl b)=count h+∑i : Interior k,count (port h i) := by
    rw [row,Fintype.sum_sum_type];apply congrArg₂ HAdd.hAdd _ rfl;rw [Fintype.sum_bool];cases b <;> cases h <;> rfl
  have inn (i : Interior k) : G.degree (.inr i)=2*count (port h i)+∑j,count (link h i j) := by
    rw [row,Fintype.sum_sum_type];simp [joined,N,network,Fintype.sum_bool,two_mul]
  have deg:=G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at deg;simp_rw [term,inn] at deg
  rw [Fintype.sum_bool,sum_add_distrib,←mul_sum,count_ports,count_links] at deg
  change G.edgeFinset.card=_
  cases h <;> simp [count] at deg <;> omega
end ResistanceSwitch
