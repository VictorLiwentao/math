module

public import SolvedProblems.TypeDAlternation
public import SolvedProblems.TypeDOrdered
public import SolvedProblems.TypeDDegrees
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section
namespace TypeDEulerian
open Polynomial
noncomputable section

theorem eval_total_lead {q : ℝ} (hq : 0<q) (k : ℕ) : 0<(rows q k).sum.leadingCoeff := by
  change 0<(rows q k).sum.coeff (rows q k).sum.natDegree
  rw [total_degree hq k]; exact (edge_coefficients hq k).2

theorem eval_total_zero {q : ℝ} (hq : 0<q) (k : ℕ) : 0<(rows q k).sum.eval 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact (edge_coefficients hq k).1

theorem head_order {l : List Poly} {t : ℝ} (hlen : 0<l.length)
    (ho : (l.map (sample t)).Pairwise (ordered t)) {p : Poly} (hp : p∈l) :
    ordered t (sample t l[0]) (sample t p) := by
  cases l with
  | nil => simp at hlen
  | cons a l =>
    rw [List.map_cons,List.pairwise_cons] at ho
    rcases List.mem_cons.mp hp with rfl|h
    · exact ordered_self _ _
    · exact ho.1 _ (List.mem_map.mpr ⟨p,h,rfl⟩)

theorem positive_sum_of_evaluation {l : List Poly} {a t : ℝ} (h : ∀ p∈l, 0≤a*p.eval t)
    (ex : ∃ p∈l, 0<a*p.eval t) : 0<a*l.sum.eval t := by
  have nonneg {L : List Poly} (hL : ∀ p∈L,0≤a*p.eval t) : 0≤a*L.sum.eval t := by
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.sum_cons,eval_add,mul_add]
      exact add_nonneg (hL _ (by simp)) (ih (fun z hz => hL z (by simp [hz])))
  induction l with
  | nil => simp at ex
  | cons b l ih =>
    have hl (p) (hp : p∈l) := h p (by simp [hp])
    rw [List.sum_cons,eval_add,mul_add]
    obtain ⟨p,hp,v⟩ := ex
    rcases List.mem_cons.mp hp with rfl|hm
    · exact add_pos_of_pos_of_nonneg v (nonneg hl)
    · exact add_pos_of_nonneg_of_pos (h b (by simp)) (ih hl ⟨p,hm,v⟩)

theorem step {q : ℝ} (hq : 0<q) (k : ℕ) (r : SimpleRoots (rows q (k+1)).sum (k+3)) :
    ∃ s : SimpleRoots (rows q (k+2)).sum (k+4), strictlyAlternates r s := by
  apply between r (total_degree hq _) (eval_total_lead hq _) (eval_total_zero hq _)
  intro i
  let t := r.root i
  let d := (rows q (k+1)).sum.derivative.eval t
  have z : (rows q (k+1)).sum.eval t=0 := r.zero i
  have dn : d≠0 := by
    intro hd
    have s := r.deriv_sign i
    change 0<(-1:ℝ)^i.val*d at s
    simp [hd] at s
  have len : 0<(rows q (k+2)).length := by rw [rows_length]; omega
  have first : (rows q (k+2))[0]'len=(rows q (k+1)).sum := first_next
  have entry (p) (hp : p ∈ rows q (k+2)) : 0≤-d*p.eval t := by
    have h := head_order len (all_ordered hq t k) hp
    rw [first] at h
    simpa [d,t,det,sample,z] using h.1
  obtain ⟨p,hp,ev⟩ := rows_no_common hq (show t≠1 by dsimp [t]; linarith [r.negative i]) (k+2)
  have h := positive_sum_of_evaluation entry ⟨p,hp,
    lt_of_le_of_ne (entry p hp) (Ne.symm (mul_ne_zero (neg_ne_zero.mpr dn) ev))⟩
  have hs := mul_pos (r.deriv_sign i) h
  change 0<((-1:ℝ)^i.val*d)*(-d*(rows q (k+2)).sum.eval t) at hs
  have alg : ((-1:ℝ)^i.val*d)*(-d*(rows q (k+2)).sum.eval t) =
      ((-1:ℝ)^(i.val+1)*(rows q (k+2)).sum.eval t)*d^2 := by rw [pow_succ]; ring
  rw [alg] at hs
  exact pos_of_mul_pos_left hs (sq_nonneg d)

end
end TypeDEulerian
