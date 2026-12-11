module
public import SolvedProblems.KazhdanLusztigCofactors

/-! Existence of complex colors witnessing each unbalanced minor and
evaluation of lists of colored phase contributions. -/
@[expose] public section
noncomputable section
namespace KLMasks
open MvPolynomial ZMod
open scoped Classical
variable {I R C D : Type*} {L : ℕ} [NeZero L]

namespace Graph
def evaluated (G : Graph R I C L) (x : C → ℂ) : Matrix R I ℂ :=
  Matrix.of fun r i => ∑ e : G.Edge r i, eval x
    (monomial (Square.exponent (G.color r i e)) (stdAddChar (G.phase r i e)))

theorem witness [Fintype I] [DecidableEq I] (G : Square I C L) (even : 2 ∣ L) :
    G.Unbalanced ↔ ∃ x : C → ℂ, ((eval x).mapMatrix G.matrix).det ≠ 0 := by
  rw [G.unbalanced_iff_det_ne_zero even]
  simp_rw [← RingHom.map_det]
  constructor
  · intro h
    by_contra! h'
    exact h (MvPolynomial.funext fun x => by rw [h',map_zero])
  · rintro ⟨x,hx⟩ h
    exact hx (by rw [h,map_zero])

variable [Finite I] [LinearOrder I]

theorem admissible_eval (G : Graph R I C L) (even : 2 ∣ L) (T : Set I) :
    G.Admissible T ↔ ∃ x : C → ℂ, ∃ f : T ↪ R,
      let := Fintype.ofFinite T
      ((G.evaluated x).submatrix f Subtype.val).det ≠ 0 := by
  let := Fintype.ofFinite T
  unfold Admissible
  rw [exists_comm (α := C → ℂ)]
  refine exists_congr fun f => ?_
  rw [witness _ even]
  refine exists_congr fun x => ?_
  have he : (eval x).mapMatrix (G.minor T f).matrix =
      (G.evaluated x).submatrix f Subtype.val := by
    apply Matrix.ext
    intro i j
    simp [Square.matrix,minor,evaluated,map_sum]
    rfl
  rw [he]

theorem selected_transfer (G : Graph R I C L) (H : Graph R I D L) (even : 2 ∣ L)
    (hr : Set.range G.evaluated = Set.range H.evaluated) (B : Set I) :
    G.Selected B ↔ H.Selected B := by
  have ha (T : Set I) : G.Admissible T ↔ H.Admissible T := by
    rw [admissible_eval G even,admissible_eval H even]
    constructor
    · rintro ⟨x,f,h⟩
      have hr' : G.evaluated x ∈ Set.range H.evaluated := by rw [← hr]; exact ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := hr'
      exact ⟨y,f,by rw [hy]; exact h⟩
    · rintro ⟨x,f,h⟩
      have hr' : H.evaluated x ∈ Set.range G.evaluated := by rw [hr]; exact ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := hr'
      exact ⟨y,f,by rw [hy]; exact h⟩
  simp only [Selected,ha]
end Graph

namespace Rule
def read (x : C → ℂ) (l : List (ZMod L × Option C)) : ℂ :=
  (l.map fun e => eval x (monomial (Square.exponent e.2) (stdAddChar e.1))).sum

theorem read_map (x : C → ℂ) (l : List (ZMod L)) (c : Option C) :
    read x (l.map fun j => (j,c)) = Paths.weight l * (c.map x).getD 1 := by
  cases c <;> simp [read,Paths.weight,Function.comp_def,Square.exponent,monomial_zero',
    ← C_mul_X_eq_monomial,List.sum_map_mul_right]

theorem read_flat [Fintype I] (x : C → ℂ) (l : I → List (ZMod L × Option C)) :
    read x (Finset.univ.toList.flatMap l) = ∑ i, read x (l i) := by
  have h (s : List I) : read x (s.flatMap l) = (s.map fun i => read x (l i)).sum := by
    induction s with
    | nil => simp [read]
    | cons i s ih => simp [read] at ih ⊢; exact ih
  rw [h, ←List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

theorem read_sum (x : C → ℂ) (l : List (ZMod L × Option C)) :
    (∑ i : Fin l.length, eval x
      (monomial (Square.exponent (l.get i).2) (stdAddChar (l.get i).1))) = read x l := by
  unfold read
  rw [← List.sum_ofFn]
  let h := fun e : ZMod L × Option C => eval x (monomial (Square.exponent e.2) (stdAddChar e.1))
  change (List.ofFn (h ∘ l.get)).sum = (l.map h).sum
  rw [← List.map_ofFn,List.ofFn_get]
end Rule
end KLMasks
