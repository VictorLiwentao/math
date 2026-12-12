module
public import SolvedProblems.WitsenhausenSolve
public import SolvedProblems.WitsenhausenDistance
public import SolvedProblems.WitsenhausenStopping

/-! An executable tree of near-minimizers and finite survivor tests. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial
open Grid Set
variable {B n i : ℕ} {lam σ : ℝ}

def indices (B n : ℕ) := Finset.range (retained B n).length
def candidate (B n i : ℕ) : Pieces := (retained B n)[i]?.getD (.leaf [])

theorem candidate_mem (hi : i ∈ indices B n) : candidate B n i ∈ retained B n := by
  simp only [candidate,List.getElem?_eq_getElem (Finset.mem_range.mp hi),Option.getD_some]
  exact List.getElem_mem _

theorem candidate_exists {p : Pieces} (h : p ∈ retained B n) :
    ∃ i ∈ indices B n, candidate B n i = p := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
  exact ⟨i,Finset.mem_range.mpr hi,by simp [candidate,hi]⟩

theorem complete_box (box : ParameterBox lam σ B) (n : ℕ) : Complete B n (retained B n) :=
  retained_complete (by linarith [(radius_large box (radius_bounds box n).1).1])

noncomputable def catalogueQ (box : ParameterBox lam σ B) : Catalogue B where
  ids := indices B
  decode n i := (candidate B n i).read
  exact_list n A := by
    constructor
    · intro ha
      obtain ⟨p,hp,rfl⟩ := (complete_box box n).2 _ ha
      obtain ⟨i,hi,rfl⟩ := candidate_exists hp
      exact ⟨i,hi,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ((complete_box box n).1 _ (candidate_mem hi)).2

def edgeQ (B n i j : ℕ) :=
  Pieces.closeWindow B n (candidate B n i) (candidate B (n+1) j) (tauQ B n ^ 48)

theorem edgeQ_iff (B n i j : ℕ) : edgeQ B n i j = true ↔
    ∀ t ∈ window B n, dist ((candidate B n i).read t) ((candidate B (n+1) j).read t)
      ≤ tau B n ^ 48 := by
  simp only [edgeQ,Pieces.closeWindow_iff,Rat.cast_pow,tau]

def scoreAt (B : ℕ) (l s c : ℕ → ℚ) (n i : ℕ) : ℚ :=
  if i ∈ indices B n then scoreQ B n (l n) (s n) (c n) (candidate B n i) else 0

def listsQ (box : ParameterBox lam σ B) (r : Inputs lam σ B) : Lists where
  words := indices B
  live n := by
    obtain ⟨i,hi,_⟩ := (catalogueQ box).cover box n
    exact ⟨i,hi⟩
  score := scoreAt B r.l r.s r.c
  linked := edgeQ B

attribute [local irreducible] retained candidate

theorem candidate_ordered (box : ParameterBox lam σ B) (hi : i ∈ indices B n) :
    (candidate B n i).Ordered (-radius B n) (radius B n) :=
  ((complete_box box n).1 _ (candidate_mem hi)).1

theorem listsQ_eq (box : ParameterBox lam σ B) (r : Inputs lam σ B) :
    listsQ box r = (catalogueQ box).lists box (scores box r (catalogueQ box)) := by
  have he : scoreAt B r.l r.s r.c = scores box r (catalogueQ box) := by
    funext n i
    unfold scoreAt
    by_cases hi : i ∈ indices B n
    · rw [ite_eq_left hi]
      have h : i ∈ (catalogueQ box).ids n := hi
      have ho := candidate_ordered (n := n) (i := i) box hi
      exact ((listed (n := n) (i := i) box r (catalogueQ box) h).2 (candidate B n i) ho rfl).1
    · rw [ite_eq_right hi]
      have h : i ∉ (catalogueQ box).ids n := hi
      rw [scores,dite_eq_right h]
  unfold listsQ Catalogue.lists
  rw [he]
  suffices edgeQ B = ((catalogueQ box).lists box (scores box r (catalogueQ box))).linked by
    rw [this]; rfl
  unfold Catalogue.lists
  funext n i j
  apply Bool.eq_iff_iff.mpr
  classical
  rw [edgeQ_iff,decide_eq_true_eq]
  rfl

def selectedQ (B : ℕ) (L : Lists) (n : ℕ) : Pieces :=
  let ps := (L.tree B).paths n
  if h : ps.Nonempty then candidate B n (Tree.entry (ps.min' h) n) else .leaf []

theorem selectedQ_eq (B : ℕ) (L : Lists) (alive : ∀ n, ((L.tree B).paths n).Nonempty)
    (n : ℕ) :
    selectedQ B L n = candidate B n (Tree.entry ((L.tree B).first alive n) n) := by
  simp only [selectedQ,dite_eq_left (alive n),Tree.first]

def diameterQ (B : ℕ) (L : Lists) (j m : ℕ) (d : ℚ) : Bool :=
  let S := (L.tree B).survivors j m
  decide (∀ i ∈ S, ∀ k ∈ S,
    Pieces.closeWindow B j (candidate B j i) (candidate B j k) d = true)

theorem diameterQ_iff (B : ℕ) (L : Lists) (j m : ℕ) (d : ℚ) :
    diameterQ B L j m d = true ↔
      Diameter L (fun n i => (candidate B n i).read) B j m d := by
  simp only [diameterQ,decide_eq_true_eq,Pieces.closeWindow_iff,Diameter,window]

end Witsenhausen.Score.Exact
