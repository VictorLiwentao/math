module
public import SolvedProblems.WitsenhausenRemainders

/-! Executable signed remainder chains, variations at rational points and
Sturm–Tarski queries. Only the correctness theorem refers to real roots. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial

open TauCeti.Sturm

def chain : ℕ → Uni → Uni → List Uni
  | 0, p, _ => if (headInfo p).2 = 0 then [] else [p]
  | k+1, p, q =>
    if (headInfo p).2 = 0 then []
    else if (headInfo q).2 = 0 then [p]
    else p :: chain k q (remainderQ (minus (lit 0) p) q)

theorem chain_eq (k : ℕ) (p q : Uni) (hk : (poly q).degree < k) :
    (chain k p q).map poly = sturmSeq (poly p) (poly q) := by
  induction k generalizing p q with
  | zero =>
    have hq : poly q = 0 := by
      by_contra h
      rw [degree_eq_natDegree h] at hk
      exact (Nat.not_lt_zero _) (WithBot.coe_lt_coe.mp hk)
    by_cases hp : poly p = 0
    · simp [chain,head_zero,hp]
    simp [chain,head_zero,hp,hq,sturmSeq_cons hp]
  | succ k ih =>
    by_cases hp : poly p = 0
    · simp [chain,head_zero,hp]
    by_cases hq : poly q = 0
    · simp [chain,head_zero,hp,hq,sturmSeq_cons hp]
    have he : poly (remainderQ (minus (lit 0) p) q) = -poly p % poly q := by
      simp [remainderQ_eq _ _ hq]
    have hd : (poly (remainderQ (minus (lit 0) p) q)).degree < k := by
      rw [he]
      have h := degree_mod_lt (-poly p) hq
      rw [degree_eq_natDegree hq] at h hk
      exact h.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hk)))
    simp only [chain,head_zero,hp,hq,ite_false,List.map_cons,ih q _ hd,he,sturmSeq_cons hp]

theorem eval_cast (p : Uni) (x : ℚ) : ((plug x p:ℚ):ℝ) = (poly p).eval (x:ℝ) := by
  rw [eval_poly]
  exact val_plug real _ _

def variations (L : List Uni) (x : ℚ) : ℕ :=
  List.signVariations (L.map (plug x))

theorem variations_eq (L : List Uni) (x : ℚ) :
    variations L x = signVariationsAt (L.map poly) x := by
  have hs (q : ℚ) : SignType.sign (q:ℝ) = SignType.sign q := by
    rcases lt_trichotomy q 0 with h|h|h
    · rw [sign_neg h,sign_neg (by exact_mod_cast h : (q:ℝ) < 0)]
    · simp [h]
    rw [sign_pos h,sign_pos (by exact_mod_cast h : (0:ℝ) < q)]
  rw [variations,signVariationsAt_def,←List.signVariations_map hs,List.map_map,List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => eval_cast p x

def query (p f : Uni) (l r : ℚ) : ℤ :=
  let q := times f (diff p)
  let xs := chain ((headInfo q).1+1) p q
  (variations xs l:ℤ) - variations xs r

theorem query_eq (p f : Uni) {l r : ℚ} (hlr : l < r)
    (hl : (poly p).eval (l:ℝ) ≠ 0) (hr : (poly p).eval (r:ℝ) ≠ 0) :
    query p f l r =
      ∑ t ∈ (poly p).roots.toFinset.filter (fun t => (l:ℝ) < t ∧ t < (r:ℝ)),
        (SignType.sign ((poly f).eval t) : ℤ) := by
  have h (q : Uni) : (poly q).degree < ((headInfo q).1+1:ℕ) := by
    rw [(info q).1]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  simp only [query,variations_eq,chain_eq _ _ _ (h _),poly_times,poly_diff]
  exact sum_sign_sturmSeq _ _ (by exact_mod_cast hlr) hl hr

end Witsenhausen.Score.Exact
