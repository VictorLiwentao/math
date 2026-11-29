module

public import SolvedProblems.SphericalEntropyCardinal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

open Finset

namespace SphericalEntropy
namespace Terms

theorem flatten_eval {s} (l : List (Terms s)) : eval l.flatten = (l.map eval).sum := by
  induction l with
  | nil => simp [eval]
  | cons p l ih => simp [eval_append,ih]

theorem flatten_mass {s} (l : List (Terms s)) : mass l.flatten = (l.map mass).sum := by
  induction l with
  | nil => simp [mass]
  | cons p l ih => simp [mass_append,ih]

noncomputable def weighted {s} (r : ℝ) (p : Terms s) := mul [(r,[])] p

theorem weighted_eval {s} (r : ℝ) (p : Terms s) : eval (weighted r p) = r • eval p := by
  rw [weighted,eval_mul]
  ext
  simp [eval,wordEval]

theorem weighted_mass {s} (r : ℝ) (p : Terms s) : mass (weighted r p) = |r| * mass p := by rw [weighted,mass_mul]; simp [mass]

theorem weighted_degree {s k} (r : ℝ) {p : Terms s} (hp : degreeLE p k) : degreeLE (weighted r p) k := by
  simpa [weighted] using degree_mul (p:=[(r,[])]) (k:=0) (by simp [degreeLE]) hp

end Terms

noncomputable def combination {s t} (c : GridIndex s t → ℝ) : Terms s :=
  (univ.toList.map fun u => Terms.weighted (c u) (cardPoly u)).flatten

theorem combination_eval {s t} (c : GridIndex s t → ℝ) (x : Sphere s) :
    Terms.eval (combination c) x = ∑ u, c u*Terms.eval (cardPoly u) x := by
  simp [combination,Terms.flatten_eval,List.map_map,Finset.sum_map_toList,ContinuousMap.sum_apply,Terms.weighted_eval,Function.comp_def]

theorem combination_mass {s t} (c : GridIndex s t → ℝ) (hc : ∀ u, |c u|≤1) :
    Terms.mass (combination c) ≤ (t+1:ℝ)^s * 2^(s*(t+1)) := by
  rw [combination,Terms.flatten_mass,List.map_map,Finset.sum_map_toList]
  calc _ ≤ ∑ _u : GridIndex s t, (2:ℝ)^(s*(t+1)) := sum_le_sum (fun i _ => by
           change Terms.mass (Terms.weighted (c i) (cardPoly i))≤_
           rw [Terms.weighted_mass]
           simpa using mul_le_mul (hc i) (card_mass i) (Terms.mass_nonneg _) zero_le_one)
       _ = _ := by simp [GridIndex]

theorem combination_degree {s t} (c : GridIndex s t → ℝ) : Terms.degreeLE (combination c) (s*(t+1)) := by
  intro u hu
  obtain ⟨p,hp,hu⟩ := List.mem_flatten.mp hu
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
  exact Terms.weighted_degree _ (card_degree _) _ hu

/-- An explicit polynomial misses all N+1 nodes, has bounded coefficient
mass and degree, and takes a definite value at a point of the unit sphere. -/
theorem missed_polynomial {s t N : ℕ} (X : Fin (N+1) → Sphere s) (hsize : N+1 < (t+1)^s) :
    ∃ (p : Terms s) (x : Sphere s), Terms.degreeLE p (s*(t+1)) ∧
      Terms.mass p ≤ (t+1:ℝ)^s*2^(s*(t+1)) ∧
      (base s t)⁻¹^(s*(t+1)) ≤ |Terms.eval p x| ∧ ∀ i, Terms.eval p (X i) = 0 := by
  classical
  let M : Matrix (Fin (N+1)) (GridIndex s t) ℝ := fun i u => Terms.eval (cardPoly u) (X i)
  have hr : Module.finrank ℝ (Fin (N+1)→ℝ) < Module.finrank ℝ (GridIndex s t→ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card,GridIndex] using hsize
  obtain ⟨v,hv,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f:=M.mulVecLin) hr)
  obtain ⟨g,_,hmax⟩ := univ.exists_max_image (fun u => |v u|) univ_nonempty
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hnz
  have hn : 0 < |v g| := (abs_pos.mpr hj).trans_le (hmax j (mem_univ _))
  let c (u) := v u / |v g|
  have hc (u) : |c u|≤1 := by
    change |v u / (|v g|)|≤1
    rw [abs_div,abs_abs,div_le_one hn]
    exact hmax _ (mem_univ _)
  have hcg : |c g|=1 := by change |v g / (|v g|)|=1; rw [abs_div,abs_abs,div_self hn.ne']
  refine ⟨combination c,gridPoint g,combination_degree c,combination_mass c hc,?_,?_⟩
  · rw [combination_eval,sum_eq_single g (fun u _ hu => by simp [card_off hu]) (by simp),abs_mul,hcg,one_mul]
    exact card_diag g
  · intro i
    have hrow := congrFun (LinearMap.mem_ker.mp hv) i
    change (∑ u, M i u * v u) = 0 at hrow
    rw [combination_eval]
    calc _ = (∑ u, M i u*v u) / |v g| := by rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro u _; dsimp [c,M]; ring
         _ = 0 := by simp [hrow]

end SphericalEntropy
