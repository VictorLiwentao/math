module

public import SolvedProblems.TypeDRoots
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
namespace TypeDEulerian
open Polynomial Finset
noncomputable section

def strictlyAlternates {n : ℕ} {p h : Poly} (r : SimpleRoots p n) (s : SimpleRoots h (n+1)) : Prop :=
  ∀ i, s.root i.succ<r.root i ∧ r.root i<s.root i.castSucc

theorem left_sample {p : Poly} {n : ℕ} (lead : 0<p.leadingCoeff) (r : Fin n→ℝ) :
    ∃ b : ℝ, b<0 ∧ (∀ i,b<r i) ∧ 0<(-1:ℝ)^p.natDegree*p.eval b := by
  classical
  obtain ⟨v,hv⟩ := (Set.finite_range r).bddBelow
  obtain ⟨w,hw⟩ := (p.roots.toFinset.finite_toSet).bddBelow
  let b := min 0 (min v w)-1
  have hb : b<min 0 (min v w) := by dsimp [b]; linarith
  refine ⟨b,hb.trans_le (min_le_left _ _),fun i =>
    ((hb.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).trans_le (hv (Set.mem_range_self i)),?_⟩
  have h := p.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
    (x:=b) (fun y hy => ?_) lead.le
  · simpa [Int.cast_negOnePow_natCast] using h
  · have pn : p≠0 := fun e => by simpa [e] using lead
    exact ((hb.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
      (hw (by simpa using (mem_roots pn).mpr hy))

theorem strictAnti_snoc {n} {r : Fin n→ℝ} (hr : StrictAnti r) {b : ℝ} (hb : ∀ i,b<r i) :
    StrictAnti (Fin.snoc r b) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact False.elim ((Fin.le_last j).not_gt hij)
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa using hb i
    | cast j => simpa using hr (by simpa using hij)

theorem strictAnti_cons {n} {r : Fin n→ℝ} (hr : StrictAnti r) {b : ℝ} (hb : ∀ i,r i<b) :
    StrictAnti (Fin.cons b r) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (lt_irrefl _ hij)
    | succ j => simpa using hb j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero _) hij)
    | succ j => simpa using hr (by simpa using hij)

theorem between {p g : Poly} {n : ℕ} (r : SimpleRoots p n) (d : g.natDegree=n+1)
    (lead : 0<g.leadingCoeff) (atZero : 0<g.eval 0)
    (signs : ∀ i,0<(-1:ℝ)^(i.val+1)*g.eval (r.root i)) :
    ∃ s : SimpleRoots g (n+1), strictlyAlternates r s := by
  obtain ⟨b,hb,below,left⟩ := left_sample lead r.root
  let u : Fin (n+2)→ℝ := Fin.cons 0 (Fin.snoc r.root b)
  have neg (j : Fin (n+1)) : Fin.snoc (α := fun _ => ℝ) r.root b j<0 := by
    cases j using Fin.lastCases <;> simp [r.negative,hb]
  have hu : StrictAnti u := strictAnti_cons (strictAnti_snoc r.decreasing below) neg
  have hs (i : Fin (n+2)) : 0<(-1:ℝ)^i.val*g.eval (u i) := by
    cases i using Fin.cases with
    | zero => simpa [u] using atZero
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa [u,d] using left
      | cast i => simpa [u] using signs i
  obtain ⟨z,hz,gaps,zeros⟩ := interval_roots u hu hs
  have nz (i : Fin (n+1)) : z i<0 := (gaps i).2.trans_le (show u i.castSucc≤u 0 from hu.antitone (Fin.zero_le _))
  obtain ⟨s,es⟩ := simple_of_roots d lead z hz nz zeros
  refine ⟨s,fun i => ?_⟩
  rw [es]
  exact ⟨by simpa [u] using (gaps i.succ).2,by simpa [u] using (gaps i.castSucc).1⟩

end
end TypeDEulerian
