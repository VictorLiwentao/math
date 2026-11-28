module

public import SolvedProblems.RootedEnumeratorResponse
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RootedEnumerator

open Polynomial RootedEnumerator.Tree

/-- Evaluating on a terminal segment of the root-of-unity alphabet is polynomial
in the starting power. At the resonant degree there is also a linear term in
the number of remaining positions. -/
structure Profile (ζ : ℂ) (n : ℕ) (t : Tree) (tail : List ℂ) where
  poly : ℂ[X]
  degree : t.size < n → poly.natDegree = t.size
  leading : t.size < n → poly.leadingCoeff = t.leading ζ
  atOne : poly.eval 1 = t.eval tail
  value (a m : ℕ) (h : a+m=n) : t.eval (block ζ a m ++ tail) =
    poly.eval (ζ^a) + (m : ℂ) * (if t.size = n then t.numerator ζ else 0)

theorem response_step {ζ : ℂ} {n k : ℕ} (s : Fin k → Bool) (t : Fin k → Tree) (tail : List ℂ)
    (P : ∀ j, Profile ζ n (t j) tail) (ht : (node k s t).size ≤ n)
    (a m : ℕ) (ham : a+(m+1)=n) :
    (node k s t).eval (block ζ a (m+1) ++ tail) =
    (rootPoly ζ s (fun j => (P j).poly)).eval (ζ^a) + (node k s t).eval (block ζ (a+1) m ++ tail) := by
  rw [rootPoly_eval]
  change (node k s t).eval (ζ^a :: (block ζ (a+1) m ++ tail)) = _
  rw [eval_cons]
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  have small := (child_lt k s t j).trans_le ht
  cases h : s j with
  | false =>
    simpa [h,small.ne,block] using (P j).value a (m+1) ham
  | true =>
    simpa [h,small.ne,pow_succ,mul_comm] using (P j).value (a+1) m (by omega)

noncomputable def buildProfile {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree) (tail : List ℂ)
    (ht : t.size ≤ n) : Profile ζ n t tail := by
  induction t with
  | node k s t ih =>
    let T := node k s t
    let P (j) := ih j ((child_lt k s t j).le.trans ht)
    let H := rootPoly ζ s (fun j => (P j).poly)
    have hsmall (j) := (child_lt k s t j).trans_le ht
    obtain ⟨hdeg,hlc⟩ := rootPoly_top ζ (hz.ne_zero ((size_pos _).trans_le ht).ne') s t
      (fun j => (P j).poly) (fun j => (P j).degree (hsmall j)) (fun j => (P j).leading (hsmall j))
    have degreeH : H.natDegree = T.size := hdeg
    have leadH : H.leadingCoeff = T.numerator ζ := hlc
    let p := normalize (geometricIntegral ζ n H) (T.eval tail)
    have hOne : p.eval 1 = T.eval tail := normalize_at_one .. 
    have hcoeff (hsmall : T.size < n) : p.coeff T.size = T.leading ζ := by
      rw [Tree.leading_eq]
      change (normalize _ _).coeff _ = _
      rw [normalize_coeff_pos _ _ T.size_pos.ne',coefficient_integral,ite_eq_left hsmall,← degreeH,coeff_natDegree,leadH]
    have hd (hsmall : T.size < n) : p.natDegree = T.size := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · exact (degree_normalize_le ..).trans ((degree_integral_le ..).trans degreeH.le)
      · rw [hcoeff hsmall]
        exact leading_ne hz T hsmall
    refine ⟨p,hd,fun h => ?_,hOne,?_⟩
    · rw [← coeff_natDegree,hd h,hcoeff h]
    · intro a m ham
      have hn : H.coeff n = (if T.size = n then T.numerator ζ else 0) := by
        split_ifs with heq
        · rw [← heq,← degreeH,coeff_natDegree,leadH]
        · exact coeff_eq_zero_of_natDegree_lt (degreeH.trans_lt (lt_of_le_of_ne ht heq))
      induction m generalizing a with
      | zero =>
        simp only [add_zero] at ham
        subst a
        simpa [block,hz.pow_eq_one] using hOne.symm
      | succ m ih =>
        rw [response_step s t tail P ht a m ham,ih (a+1) (by omega)]
        have step := integral_step hz H (degreeH.le.trans ht) (rootPoly_zero ..) (ζ^a)
        have one : (ζ^a)^n = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
        rw [one,mul_one,hn] at step
        have step' : p.eval (ζ^a) - p.eval (ζ^(a+1)) =
            H.eval (ζ^a) - (if T.size = n then T.numerator ζ else 0) := by
          rw [pow_succ',normalize_step]
          exact step
        change H.eval (ζ^a) + (p.eval (ζ^(a+1)) + (m : ℂ) * _) = _
        push_cast
        linear_combination -step'

/-- Inserting one full block anywhere in an alphabet fixes every smaller tree
enumerator. At exactly the block size it adds a nonzero constant. -/
theorem insert_block {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree) (ht : t.size ≤ n)
    (before after : List ℂ) :
    t.eval (before ++ block ζ 0 n ++ after) = t.eval (before ++ after) +
      (n : ℂ) * (if t.size = n then t.numerator ζ else 0) := by
  induction t generalizing before after with
  | node k s t ih =>
    induction before with
    | nil =>
      let P := buildProfile hz (node k s t) after ht
      simpa [P.atOne] using P.value 0 n (by simp)
    | cons x xs hxs =>
      simp only [List.cons_append,eval_cons,hxs,← add_assoc]
      congr 2
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      have hlt := (child_lt k s t j).trans_le ht
      cases he : s j with
      | true => simpa [he,hlt.ne] using ih j hlt.le xs after
      | false => simpa [he,hlt.ne] using ih j hlt.le (x :: xs) after

end RootedEnumerator
