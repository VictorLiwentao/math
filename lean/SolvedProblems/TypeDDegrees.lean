module

public import SolvedProblems.TypeDRows
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section
namespace TypeDEulerian
open Polynomial
noncomputable section

def bounded (n : ℕ) (p : Poly) := (∀ k, 0≤p.coeff k) ∧ (∀ k, n<k → p.coeff k=0)

theorem bounded_add {n} {p g : Poly} (hp : bounded n p) (hg : bounded n g) : bounded n (p+g) :=
  ⟨fun k => by rw [coeff_add]; exact add_nonneg (hp.1 k) (hg.1 k),
   fun k hk => by rw [coeff_add,hp.2 k hk,hg.2 k hk,add_zero]⟩

theorem bounded_sum {n} {l : List Poly} (h : ∀ p∈l, bounded n p) : bounded n l.sum := by
  induction l with
  | nil => simp [bounded]
  | cons b l ih =>
    exact bounded_add (h b (by simp)) (ih (fun p hp => h p (by simp [hp])))

theorem bounded_X {n} {p : Poly} (hp : bounded n p) : bounded (n+1) (X*p) := by
  constructor
  · intro k; cases k with
    | zero => simp
    | succ k => simpa [coeff_X_mul] using hp.1 k
  · intro k hk; cases k with
    | zero => omega
    | succ k => rw [coeff_X_mul]; exact hp.2 k (by omega)

theorem bounded_C_mul {n} {p : Poly} {w : ℝ} (hw : 0≤w) (hp : bounded n p) :
    bounded n (C w*p) := by
  constructor
  · intro k; rw [coeff_C_mul]; exact mul_nonneg hw (hp.1 k)
  · intro k hk; rw [coeff_C_mul,hp.2 k hk,mul_zero]

theorem bounded_splice {n} {l : List Poly} (h : ∀ p∈l, bounded n p) (k : ℕ) :
    bounded (n+1) (splice l k) := by
  have v := bounded_sum (fun p (hp : p∈l.drop k) => h p (List.mem_of_mem_drop hp))
  exact bounded_add (bounded_X (bounded_sum (fun p hp => h p (List.mem_of_mem_take hp))))
    ⟨v.1,fun i hi => v.2 i (by omega)⟩

theorem rows_bounded {q : ℝ} (hq : 0<q) (k : ℕ) : ∀ p∈rows q k, bounded (k+2) p := by
  induction k with
  | zero =>
    intro p hp
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hp
    have base (i : ℕ) (h : i≤2) : bounded 2 ((X:Poly)^i) := by
      constructor
      · intro j; simp [coeff_X_pow]; split <;> positivity
      · intro j hj; simp [coeff_X_pow,show j≠i by omega,show i≠j by omega]
    rcases hp with rfl|rfl|rfl|rfl
    · simpa using base 0 (by decide)
    · simpa using base 1 (by decide)
    · simpa using bounded_C_mul hq.le (base 1 (by decide))
    · exact bounded_C_mul hq.le (base 2 (by decide))
  | succ k ih =>
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact bounded_C_mul (weight_pos hq _ _).le (bounded_splice ih _)

theorem coeff_le_total {n} {l : List Poly} (h : ∀ p∈l, bounded n p) {p : Poly}
    (hp : p∈l) (k : ℕ) : p.coeff k≤l.sum.coeff k := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    have subset (z) (hz : z∈l) := h z (by simp [hz])
    rw [List.sum_cons,coeff_add]
    rcases List.mem_cons.mp hp with rfl|hm
    · exact le_add_of_nonneg_right ((bounded_sum subset).1 k)
    · exact (ih subset hm).trans (le_add_of_nonneg_left ((h a (by simp)).1 k))

theorem last_next {q : ℝ} {n : ℕ} {l : List Poly} (hl : l.length=2*n) :
    C q*(X*l.sum)∈next q n l := by
  let i : Fin (2*(n+1)) := ⟨2*n+1,by omega⟩
  apply List.mem_ofFn.mpr
  refine ⟨i,?_⟩
  have e : cut n i=l.length := by dsimp [cut,i]; split <;> omega
  simp [weight,i,show ¬2*n+1≤n by omega,e,splice]

theorem edge_coefficients {q : ℝ} (hq : 0<q) (k : ℕ) :
    0<(rows q k).sum.coeff 0 ∧ 0<(rows q k).sum.coeff (k+2) := by
  induction k with
  | zero => simp [rows,coeff_X_pow,coeff_X,coeff_one,hq]
  | succ k ih =>
    have hs : ∀ p∈next q (k+2) (rows q k), bounded (k+3) p := rows_bounded hq (k+1)
    have hfirst : (rows q k).sum∈next q (k+2) (rows q k) := by
      rw [← first_next (q:=q) (n:=k+2) (l:=rows q k)]
      exact List.getElem_mem _
    have hlast := last_next (q:=q) (rows_length q k)
    constructor
    · exact ih.1.trans_le (coeff_le_total hs hfirst 0)
    · apply lt_of_lt_of_le _ (coeff_le_total hs hlast (k+3))
      rw [coeff_C_mul,coeff_X_mul]
      exact mul_pos hq ih.2

theorem total_degree {q : ℝ} (hq : 0<q) (k : ℕ) : (rows q k).sum.natDegree=k+2 :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr (bounded_sum (rows_bounded hq k)).2)
    (le_natDegree_of_ne_zero (edge_coefficients hq k).2.ne')

end
end TypeDEulerian
