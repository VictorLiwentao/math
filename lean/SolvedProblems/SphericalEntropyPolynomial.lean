module

public import SolvedProblems.SphericalEntropyFeatures
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Finset

namespace SphericalEntropy

abbrev Word (s : ℕ) := List (Fin (s+1))
abbrev Terms (s : ℕ) := List (ℝ × Word s)

noncomputable def wordEval {s} (w : Word s) : Observable s := (w.map coordinate).prod

theorem wordFeature {s} (w : Word s) : wordEval w = feature w.get := by
  change _ = ∏ j, coordinate (w.get j)
  unfold wordEval
  rw [← Fin.prod_ofFn,←List.ofFn_getElem_eq_map]
  rfl

theorem coord_le {s} (i : Fin (s+1)) (x : Sphere s) : |coordinate i x|≤1 := by
  simpa [coordinate,Real.norm_eq_abs,sphere_norm] using PiLp.norm_apply_le (p:=2) x.val i

theorem coord_lip {s} (i : Fin (s+1)) (x y : Sphere s) : |coordinate i x-coordinate i y|≤dist x y := by
  change _ ≤ dist x.val y.val
  simpa [coordinate,Real.dist_eq] using PiLp.dist_apply_le (p:=2) x.val y.val i

theorem word_bound {s} (w : Word s) (x : Sphere s) : |wordEval w x|≤1 := by
  induction w with
  | nil => simp [wordEval]
  | cons i w ih =>
    change |coordinate i x * wordEval w x|≤1
    rw [abs_mul]
    exact (mul_le_mul (coord_le i x) ih (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

theorem word_lip {s} (w : Word s) (x y : Sphere s) :
    |wordEval w x-wordEval w y| ≤ w.length*dist x y := by
  induction w with
  | nil => simp [wordEval]
  | cons i w ih =>
    change |coordinate i x*wordEval w x-coordinate i y*wordEval w y|≤_
    have he : coordinate i x*wordEval w x-coordinate i y*wordEval w y =
        coordinate i x*(wordEval w x-wordEval w y)+(coordinate i x-coordinate i y)*wordEval w y := by ring
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul (coord_le i x) ih (abs_nonneg _) zero_le_one
    have h₂ := mul_le_mul (coord_lip i x y) (word_bound w y) (abs_nonneg _) (dist_nonneg (x:=x) (y:=y))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

namespace Terms

noncomputable def eval {s} (p : Terms s) : Observable s := (p.map fun u => u.1 • wordEval u.2).sum
noncomputable def mass {s} (p : Terms s) : ℝ := (p.map fun u => |u.1|).sum
def degreeLE {s} (p : Terms s) (k : ℕ) : Prop := ∀ u ∈ p, u.2.length≤k

theorem mass_nonneg {s} (p : Terms s) : 0≤mass p := by
  induction p with
  | nil => simp [mass]
  | cons u p ih => exact add_nonneg (abs_nonneg _) ih

theorem test_bound {s k} (p : Terms s) (hd : degreeLE p k) (F : Test s) {B : ℝ}
    (hb : ∀ w : Word s, w.length≤k → |F (wordEval w)|≤B) : |F (eval p)| ≤ mass p*B := by
  induction p with
  | nil => simp [eval,mass]
  | cons u p ih =>
    change |F (u.1 • wordEval u.2 + eval p)| ≤ (|u.1|+mass p)*B
    rw [F.map_add,F.map_smul,smul_eq_mul,add_mul]
    exact (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _ (hd _ (by simp))) (abs_nonneg _))
      (ih (fun v hv => hd _ (by simp [hv]))))

theorem lip {s k} (p : Terms s) (hd : degreeLE p k) (x y : Sphere s) :
    |eval p x-eval p y|≤mass p*(k:ℝ)*dist x y := by
  induction p with
  | nil => simp [eval,mass]
  | cons u p ih =>
    change |u.1*wordEval u.2 x+eval p x-(u.1*wordEval u.2 y+eval p y)|≤(|u.1|+mass p)*k*dist x y
    rw [show u.1*wordEval u.2 x+eval p x-(u.1*wordEval u.2 y+eval p y) =
        u.1*(wordEval u.2 x-wordEval u.2 y)+(eval p x-eval p y) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,add_mul,add_mul,mul_assoc]
    apply add_le_add _ (ih fun v hv => hd _ (by simp [hv]))
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (word_lip _ x y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd u (by simp)) dist_nonneg)

noncomputable def mul {s} (p q : Terms s) : Terms s :=
  p.flatMap fun u => q.map fun v => (u.1*v.1,u.2++v.2)

theorem eval_append {s} (p q : Terms s) : eval (p++q) = eval p + eval q := by simp [eval]
theorem mass_append {s} (p q : Terms s) : mass (p++q) = mass p + mass q := by simp [mass]

theorem eval_mul {s} (p q : Terms s) : eval (mul p q) = eval p * eval q := by
  induction p with
  | nil => simp [eval,mul]
  | cons u p ih =>
    change eval (_ ++ mul p q) = (u.1 • wordEval u.2 + eval p)*eval q
    rw [eval_append,ih,add_mul]; congr 1
    clear ih
    induction q with
    | nil => simp [eval]
    | cons v q ih' =>
      change (u.1*v.1) • wordEval (u.2++v.2) + _ = _ * (v.1 • wordEval v.2 + eval q)
      rw [mul_add,←ih']; congr 1; ext x
      change (u.1*v.1)*wordEval (u.2++v.2) x=(u.1*wordEval u.2 x)*(v.1*wordEval v.2 x)
      have hw : wordEval (u.2++v.2)=wordEval u.2 * wordEval v.2 := by simp [wordEval]
      rw [hw,ContinuousMap.mul_apply]; ring

theorem mass_mul {s} (p q : Terms s) : mass (mul p q) = mass p * mass q := by
  induction p with
  | nil => simp [mass,mul]
  | cons u p ih =>
    change mass (_ ++ mul p q) = (|u.1|+mass p)*mass q
    rw [mass_append,ih,add_mul]; congr 1
    clear ih
    induction q with
    | nil => simp [mass]
    | cons v q ih' =>
      change |u.1*v.1| + _ = _*(|v.1|+mass q)
      rw [abs_mul,mul_add,←ih']; rfl

theorem degree_mul {s k l} {p q : Terms s} (hp : degreeLE p k) (hq : degreeLE q l) :
    degreeLE (mul p q) (k+l) := by
  rintro u hu
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact (List.length_append ..).le.trans (Nat.add_le_add (hp _ hv) (hq _ hz))

end Terms
end SphericalEntropy
