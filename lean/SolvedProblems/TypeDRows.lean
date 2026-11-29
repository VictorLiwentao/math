module

public import SolvedProblems.TypeDJets
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace TypeDEulerian
open Polynomial
noncomputable section

abbrev Poly := Polynomial ℝ

/-- Ceiling of n*i/(n+1) for 0 ≤ i < 2*(n+1). -/
def cut (n i : ℕ) : ℕ := if i≤n then i else i-1

def weight (q : ℝ) (n i : ℕ) : ℝ := if i≤n then 1 else q

def splice (l : List Poly) (k : ℕ) : Poly := X*(l.take k).sum + (l.drop k).sum

def next (q : ℝ) (n : ℕ) (l : List Poly) : List Poly :=
  List.ofFn fun i : Fin (2*(n+1)) => C (weight q n i) * splice l (cut n i)

/-- Yang–Zhang rows divided by 1+q. The zeroth index denotes rank two. -/
def rows (q : ℝ) : ℕ → List Poly
  | 0 => [1,X,C q*X,C q*X^2]
  | k+1 => next q (k+2) (rows q k)

def eulerian (q : ℝ) (n : ℕ) : Poly := (rows q (n-2)).sum

def sample (t : ℝ) (p : Poly) : Jet := (p.eval t,p.derivative.eval t)

def scale (c : ℝ) (a : Jet) : Jet := (c*a.1,c*a.2)

theorem weight_pos {q : ℝ} (hq : 0<q) (n i : ℕ) : 0<weight q n i := by
  dsimp [weight]; split <;> positivity

theorem ordered_scale {t w v : ℝ} {a b : Jet} (wa : 0≤w) (vb : 0≤v)
    (h : ordered t a b) : ordered t (scale w a) (scale v b) := by
  have eq1 : det (scale w a) (scale v b) = w*v*det a b := by dsimp [det,scale]; ring
  have eq2 : det (scale v b) (mulX t (scale w a))=w*v*det b (mulX t a) := by dsimp [det,mulX,scale]; ring
  exact ⟨eq1 ▸ mul_nonneg (mul_nonneg wa vb) h.1, eq2 ▸ mul_nonneg (mul_nonneg wa vb) h.2⟩

@[simp] theorem sample_zero (t : ℝ) : sample t 0 = 0 := by simp [sample]
@[simp] theorem sample_add (t : ℝ) (p r : Poly) : sample t (p+r)= sample t p+sample t r := by
  ext <;> simp [sample]

@[simp] theorem sample_X_mul (t : ℝ) (p : Poly) : sample t (X*p)=mulX t (sample t p) := by
  ext <;> simp [sample,mulX,derivative_mul]

@[simp] theorem sample_C_mul (t w : ℝ) (p : Poly) : sample t (C w*p)=scale w (sample t p) := by
  ext <;> simp [sample,scale,derivative_mul]

theorem sample_sum (t : ℝ) (l : List Poly) : sample t l.sum=(l.map (sample t)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

theorem sample_splice (t : ℝ) (l : List Poly) (k : ℕ) :
    sample t (splice l k)=mix t (l.map (sample t)) k := by
  simp [splice,mix,sample_sum]

theorem cut_mono (n : ℕ) : Monotone (cut n) := by
  intro i j h; unfold cut; split <;> split <;> omega

theorem next_ordered {q t : ℝ} (hq : 0<q) {l : List Poly}
    (hl : (l.map (sample t)).Pairwise (ordered t)) (n : ℕ) :
    ((next q n l).map (sample t)).Pairwise (ordered t) := by
  rw [next,List.map_ofFn,List.pairwise_ofFn]
  intro i j hij
  simp only [Function.comp_apply,sample_C_mul,sample_splice]
  apply ordered_scale (weight_pos hq _ _).le (weight_pos hq _ _).le
  exact ordered_mix hl (cut_mono n hij.le)

theorem rows_length (q : ℝ) (k : ℕ) : (rows q k).length=2*(k+2) := by
  cases k <;> simp [rows,next] <;> omega

theorem first_next {q : ℝ} {n : ℕ} {l : List Poly} :
    (next q n l)[0]'(by simp [next]) = l.sum := by simp [next,weight,cut,splice]

theorem splice_difference (l : List Poly) {k : ℕ} (hk : k<l.length) :
    splice l (k+1)-splice l k=(X-1)*l[k] := by
  rw [splice,splice,List.take_succ_eq_append_getElem hk,List.drop_eq_getElem_cons hk]
  simp only [List.sum_append,List.sum_nil,List.sum_cons]; ring

theorem next_no_common {q t : ℝ} (hq : 0<q) (ht : t≠1) {n : ℕ} {l : List Poly}
    (hl : l.length=2*n) (ex : ∃ p∈l, p.eval t≠0) : ∃ p∈next q n l, p.eval t≠0 := by
  by_contra! h
  have all (k : ℕ) (hk : k≤2*n) : (splice l k).eval t=0 := by
    let j : Fin (2*(n+1)) := ⟨if k≤n then k else k+1, by split <;> omega⟩
    have cj : cut n j=k := by by_cases h : k≤n <;> simp [cut,j,h] <;> omega
    have e := h (C (weight q n j)*splice l (cut n j)) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    simpa [eval_mul,eval_C,cj,(weight_pos hq n j).ne'] using e
  obtain ⟨p,hp,hn⟩ := ex
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hp
  have e := congrArg (Polynomial.eval t) (splice_difference l hk)
  simp only [eval_sub,eval_mul,eval_X,eval_one] at e
  rw [all _ (by omega),all _ (by omega),sub_self] at e
  exact hn ((mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr ht))

theorem rows_no_common {q t : ℝ} (hq : 0<q) (ht : t≠1) (k : ℕ) :
    ∃ p∈rows q k, p.eval t≠0 := by
  induction k with
  | zero => exact ⟨1,by simp [rows],by simp⟩
  | succ k ih => exact next_no_common hq ht (rows_length q k) ih

end
end TypeDEulerian
