module

public import SolvedProblems.SphericalEntropyPolynomial
public import SolvedProblems.SphericalEntropyGrid

@[expose] public section

open Finset

namespace SphericalEntropy
namespace Terms

noncomputable def product {s} : List (Terms s) → Terms s
  | [] => [(1,[])]
  | p::ps => mul p (product ps)

theorem product_eval {s} (ps : List (Terms s)) : eval (product ps) = (ps.map eval).prod := by
  induction ps with
  | nil => simp [product,eval,wordEval]
  | cons p ps ih => simp [product,eval_mul,ih]

theorem product_mass {s} (ps : List (Terms s)) (h : ∀ p ∈ ps, mass p≤2) : mass (product ps) ≤ 2^ps.length := by
  induction ps with
  | nil => simp [product,mass]
  | cons p ps ih =>
    rw [product,mass_mul,List.length_cons,pow_succ']
    exact mul_le_mul (h _ (by simp)) (ih fun q hq => h q (by simp [hq])) (mass_nonneg _) (by norm_num)

theorem product_degree {s} (ps : List (Terms s)) (h : ∀ p ∈ ps, degreeLE p 1) : degreeLE (product ps) ps.length := by
  induction ps with
  | nil => simp [product,degreeLE]
  | cons p ps ih =>
    simpa [product,Nat.add_comm] using degree_mul (h _ (by simp)) (ih fun q hq => h q (by simp [hq]))

end Terms

noncomputable def factor {s t} (u : GridIndex s t) (a : Fin s × Fin (t+1)) : Terms s :=
  if u a.1=a.2 then [(1,[])] else [(1,[a.1.castSucc]),(-gridCoord s a.2,[])]

theorem factor_eval {s t} (u : GridIndex s t) (a : Fin s × Fin (t+1)) (x : Sphere s) :
    Terms.eval (factor u a) x = if u a.1=a.2 then 1 else x.val a.1.castSucc-gridCoord s a.2 := by
  split_ifs with h <;> simp [factor,h,Terms.eval,wordEval,coordinate,sub_eq_add_neg]

theorem factor_mass {s t} (u : GridIndex s t) (a : Fin s × Fin (t+1)) : Terms.mass (factor u a)≤2 := by
  unfold factor
  split_ifs <;> simp [Terms.mass,abs_of_nonneg (gridCoord_nonneg _)]
  linarith [gridCoord_le_one (s:=s) a.2]

theorem factor_degree {s t} (u : GridIndex s t) (a : Fin s × Fin (t+1)) : Terms.degreeLE (factor u a) 1 := by
  unfold factor
  split_ifs <;> simp [Terms.degreeLE]

noncomputable def cardPoly {s t} (u : GridIndex s t) : Terms s := Terms.product (univ.toList.map (factor u))

theorem card_degree {s t} (u : GridIndex s t) : Terms.degreeLE (cardPoly u) (s*(t+1)) := by
  simpa [cardPoly] using Terms.product_degree (univ.toList.map (factor u)) (fun p hp => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact factor_degree _ _)

theorem card_mass {s t} (u : GridIndex s t) : Terms.mass (cardPoly u) ≤ 2^(s*(t+1)) := by
  simpa [cardPoly] using Terms.product_mass (univ.toList.map (factor u)) (fun p hp => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact factor_mass _ _)

theorem card_eval {s t} (u : GridIndex s t) (x : Sphere s) :
    Terms.eval (cardPoly u) x = ∏ a : Fin s × Fin (t+1), (if u a.1=a.2 then 1 else x.val a.1.castSucc-gridCoord s a.2) := by
  simp [cardPoly,Terms.product_eval,List.map_map,Finset.prod_map_toList,ContinuousMap.prod_apply,factor_eval,Function.comp_def]

theorem card_off {s t} {u v : GridIndex s t} (huv : u≠v) : Terms.eval (cardPoly u) (gridPoint v) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp huv
  rw [card_eval]
  apply Finset.prod_eq_zero (i:=(i,v i)) (Finset.mem_univ _)
  simp [hi]

theorem card_diag {s t} (u : GridIndex s t) :
    (base s t)⁻¹^(s*(t+1)) ≤ |Terms.eval (cardPoly u) (gridPoint u)| := by
  rw [card_eval,Finset.abs_prod]
  have h (a : Fin s × Fin (t+1)) : (base s t)⁻¹ ≤ |if u a.1=a.2 then 1 else (gridPoint u).val a.1.castSucc-gridCoord s a.2| := by
    split_ifs with ha
    · simpa using (inv_le_one_of_one_le₀ (base_one s t))
    · simpa using gridCoord_sep (s:=s) ha
  simpa using (Finset.prod_le_prod₀ (s:=(univ : Finset (Fin s × Fin (t+1)))) (fun _ _ => inv_nonneg.mpr (zero_le_one.trans (base_one s t))) (fun a _ => h a))

end SphericalEntropy
