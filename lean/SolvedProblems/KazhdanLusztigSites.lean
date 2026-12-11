module
public import SolvedProblems.KazhdanLusztigWalk

/-! Evaluation at the second graph's path weights. These give a solution
of every quadratic relation with all simple roots set to one. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open ZMod (stdAddChar)
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

section
variable {L : ℕ} [NeZero L] (j : S → S → ZMod L)

def sites : {n : ℕ} → (Fin n → S) → Mask n → Fin n → ℂ
  | 0, _, _, _ => 0
  | _+1, v, f, i => Fin.cases
    (if f 0 then Paths.weight (Paths.paths j (v ∘ Fin.succ) (f ∘ Fin.succ) (v 0)) else 0)
    (sites (v ∘ Fin.succ) (f ∘ Fin.succ)) i

theorem site_zero (v : Fin (n+1) → S) (f : Mask (n+1)) :
    sites j v f 0 = if f 0 then
      Paths.weight (Paths.paths j (v ∘ Fin.succ) (f ∘ Fin.succ) (v 0)) else 0 := by
  rw [sites,Fin.cases_zero]

theorem site_succ (v : Fin (n+1) → S) (f : Mask (n+1)) (i : Fin n) :
    sites j v f i.succ = sites j (v ∘ Fin.succ) (f ∘ Fin.succ) i := by
  rw [sites,Fin.cases_succ]

theorem path_sum (v : Fin n → S) (f : Mask n) (s : S) :
    Paths.weight (Paths.paths j v f s) =
      1 + ∑ i, Paths.pairing j (v i) s * sites j v f i := by
  induction n with
  | zero => simp [Paths.paths,Paths.weight]
  | succ n ih =>
    rw [Paths.paths,Fin.sum_univ_succ,site_zero]
    simp only [site_succ]
    cases e : f 0 <;>
      simp only [ite_true,Bool.false_eq_true,ite_false,Paths.weight_append,Paths.weight_shift,
        ih,Function.comp_apply,Paths.pairing] <;> ring

theorem site_relation (v : Fin n → S) (f : Mask n) (i : Fin n) :
    sites j v f i ^ 2 =
      (1 + ∑ k, if i < k then Paths.pairing j (v k) (v i) * sites j v f k else 0) *
        sites j v f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [site_zero,Fin.sum_univ_succ]
      cases h : f 0 <;> simp [site_succ,path_sum,sq]
    | succ i =>
      rw [Fin.sum_univ_succ]
      simpa only [site_succ,Fin.not_lt_zero,ite_false,zero_add,Fin.succ_lt_succ_iff,
        Function.comp_apply] using ih (v ∘ Fin.succ) (f ∘ Fin.succ) i

theorem all_product (v : Fin n → S) (a f : Mask n) :
    Paths.weight (allPaths j v a f) = ∏ i, if a i then sites j v f i else 1 := by
  induction n with
  | zero => simp [allPaths,Paths.weight]
  | succ n ih =>
    rw [allPaths,Fin.prod_univ_succ,site_zero]
    cases ha : a 0 <;> cases hf : f 0 <;>
      simp [site_succ,Paths.weight_combine,ih,mul_comm,
        show Paths.weight ([] : List (ZMod L)) = 0 from rfl]

end

def sample (M : CoxeterMatrix S) (w : Fin n → S) (f : Mask n) :=
  sites (labels w (M := M)) w f

theorem sample_relations (M : CoxeterMatrix S) (w : Fin n → S) (f : Mask n) :
    Relations M (w := w) (fun _ => 1) (sample M w f) :=
  fun i => site_relation (labels w (M := M)) w f i

def readAt (M : CoxeterMatrix S) (w : Fin n → S) (f : Mask n) : Free w →ₗ[ℂ] ℂ :=
  evaluate (fun _ => 1) (sample M w f)

theorem read_atom (M : CoxeterMatrix S) (f : Mask n) (x : State w) :
    readAt M w f (atom x) = Paths.weight (allPaths (labels w (M := M)) w x.1 f) := by
  simp [readAt,evaluate_atom,all_product,sample]

theorem read_letter (M : CoxeterMatrix S) (f : Mask n) (s : Letter w) (v : Free w) :
    readAt M w f (letter M s v) = total w s (sample M w f) * readAt M w f v :=
  multiply _ _ (sample_relations M w f) s v

end KLMasks.Moves
