module
public import SolvedProblems.KazhdanLusztigEvaluationRing

/-! A walk really multiplies by the sum of the generators of one letter
at every solution of the quadratic relations. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open ZMod (stdAddChar)
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

variable (X : Letter w → ℂ) (Z : Fin n → ℂ)

theorem walk_eval (h : Relations M X Z) (x : State w) (l : List (Fin n))
    (hp : l.Pairwise (· < ·)) (hu : ∀ i ∈ l, ∀ j, i < j → j ∈ l)
    (labels : Fin n → List (Phase M w)) :
    evaluate X Z (collect (walk M w x l labels)) =
      (∑ i ∈ l.toFinset, Paths.weight (labels i) * Z i) * evaluate X Z (atom x) := by
  induction l generalizing labels with
  | nil => simp [walk,collect]
  | cons i l ih =>
    obtain ⟨hi,hp⟩ := List.pairwise_cons.mp hp
    have hne : i ∉ l.toFinset := fun hh => lt_irrefl _ (hi _ (List.mem_toFinset.mp hh))
    have ht : ∀ j ∈ l, ∀ k, j < k → k ∈ l := by
      intro j hj k hk
      exact (List.mem_cons.mp (hu j (List.mem_cons_of_mem _ hj) k hk)).resolve_left
        (hi j hj |>.trans hk).ne'
    have he : l.toFinset = Finset.univ.filter (i < ·) := by
      ext j
      simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨hi j,fun hj => (List.mem_cons.mp (hu i (by simp) j hj)).resolve_left hj.ne'⟩
    rw [walk,eval_append,eval_labels,ih hp ht,List.toFinset_cons,Finset.sum_insert hne,
      add_mul,add_comm]
    congr 1
    rw [mul_assoc]
    congr 1
    split
    · rename_i hhit
      rw [collect_cons,map_add,map_smul,AddChar.map_zero_eq_one,one_smul,ih hp ht,he,
        Finset.sum_filter]
      change evaluate X Z (atom (emit x i)) + _ = _
      rw [eval_emit,← eval_hit X Z h x i hhit,add_mul]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      simp [Paths.weight,pair]
    rename_i hempty
    rw [collect_cons,map_add,map_smul,AddChar.map_zero_eq_one,one_smul,
      eval_insert X Z x i hempty]
    simp [collect]

def total (w : Fin n → S) (s : Letter w) (Z : Fin n → ℂ) :=
  ∑ i, if w i = s.val then Z i else 0

theorem multiply (h : Relations M X Z) (s : Letter w) (v : Free w) :
    evaluate X Z (letter M s v) = total w s Z * evaluate X Z v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh,mul_add]
  | single x c =>
    have he : Finsupp.single x c = c • atom x := by simp [atom]
    rw [he,map_smul,map_smul,map_smul,letter_atom,move,walk_eval X Z h x _
      (List.pairwise_lt_finRange _) (fun _ _ j _ => List.mem_finRange j),
      List.toFinset_finRange,smul_eq_mul,smul_eq_mul,total]
    have hweight (i : Fin n) :
        Paths.weight (if w i = s.val then [0] else [] : List (Phase M w)) * Z i =
          if w i = s.val then Z i else 0 := by split <;> simp [Paths.weight]
    simp_rw [hweight]
    ring

end KLMasks.Moves
