import DMM.Lattes
import DMM.Projective
import DMM.Correspondence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A direct proof that there are infinitely many preperiodic points on
the diagonal. The two homogeneous lifts commute exactly. The inverse
images of zero under the first one form finite invariant levels. -/
noncomputable section
namespace DMM
open Function Set Polynomial

variable {K : Type*}

def latPair [CommRing K] (i : K) (p : K × K) := (a i p.1 p.2, b i p.1 p.2)

set_option maxHeartbeats 6000000 in
lemma lat_commute [Field K] {i : K} (hi : i^2 = -1) :
    Function.Commute (latPair i) (latPair (-i)) := by
  rintro ⟨s,t⟩
  apply Prod.ext <;> simp only [latPair,a,b] <;> grind only


variable [Field K] [CharZero K]

def latRatio (i x : K) := a i x 1 / b i x 1

def latLevel (i : K) (n : ℕ) := {x : K | ((latPair i)^[n] (x,1)).1 = 0}

def latPoly (i y : K) : K[X] := a (C i) X 1 - C y * b (C i) X 1

omit [CharZero K] in
lemma lat_eval (i y x : K) : (latPoly i y).eval x = a i x 1 - y * b i x 1 := by
  simp [latPoly, a, b]

lemma lat_nonconstant {i : K} (hi : i^2 = -1) (y : K) : (latPoly i y).degree ≠ 0 := by
  intro he
  have e : (latPoly i y).eval 1 = (latPoly i y).eval (-1) := by
    rw [eq_C_of_degree_eq_zero he,eval_C,eval_C]
  rw [lat_eval,lat_eval] at e
  unfold a b at e
  have e' : (8:K) = 0 := by linear_combination 8*hi - e
  norm_num at e'

lemma lat_root {i : K} (hi : i^2 = -1) (x y : K) :
    (latPoly i y).IsRoot x ↔ b i x 1 ≠ 0 ∧ latRatio i x = y := by
  rw [Polynomial.IsRoot, lat_eval, sub_eq_zero]
  constructor
  · intro he
    have h : b i x 1 ≠ 0 := by
      intro hh
      exact one_ne_zero (lattes_base hi x 1 (by rw [he,hh,mul_zero]) hh).2
    exact ⟨h,(div_eq_iff h).mpr he⟩
  · rintro ⟨h,e⟩
    exact (div_eq_iff h).mp e

lemma lat_preimage [IsAlgClosed K] {i : K} (hi : i^2 = -1) (y : K) :
    ∃ x, b i x 1 ≠ 0 ∧ latRatio i x = y := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_root _ (lat_nonconstant hi y)
  exact ⟨x,(lat_root hi x y).mp h⟩

omit [CharZero K] in
lemma lat_hom (i c : K) (p : K × K) : latPair i (c • p) = (c^5) • latPair i p := by
  apply Prod.ext <;> simp [latPair,a,b] <;> ring

omit [CharZero K] in
lemma lat_iter_hom (i c : K) (p : K × K) (n : ℕ) :
    (latPair i)^[n] (c • p) = (c^(5^n)) • ((latPair i)^[n] p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,lat_hom,iterate_succ_apply' (latPair i) n p,
      pow_succ 5,pow_mul]

omit [CharZero K] in
lemma lat_iter_infty (i s : K) (n : ℕ) :
    (latPair i)^[n] (s,0) = (s^(5^n),0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,pow_succ 5,pow_mul]
    simp [latPair,a,b]
    ring

lemma lat_level_norm {i j x : K} (hj : j^2 = -1) (n : ℕ) :
    ((latPair i)^[n] (latPair j (x,1))).1 = 0 ↔
       b j x 1 ≠ 0 ∧ latRatio j x ∈ latLevel i n := by
  by_cases h : b j x 1 = 0
  · have ne : a j x 1 ≠ 0 := fun he => one_ne_zero (lattes_base hj x 1 he h).2
    rw [show latPair j (x,1) = (a j x 1,0) by simp [latPair,h],lat_iter_infty]
    simp [h,ne]
  · have e : latPair j (x,1) = b j x 1 • (latRatio j x, (1:K)) := by
      apply Prod.ext <;> simp [latPair,latRatio]
      field_simp
    rw [e,lat_iter_hom i _ _ n]
    simp [h,latLevel]

lemma lat_level_succ {i : K} (hi : i^2 = -1) (x : K) (n : ℕ) :
    x ∈ latLevel i (n+1) ↔ b i x 1 ≠ 0 ∧ latRatio i x ∈ latLevel i n := by
  change ((latPair i)^[n+1] (x,1)).1 = 0 ↔ _
  rw [iterate_succ_apply]
  exact lat_level_norm hi n

lemma lat_level_finite {i : K} (hi : i^2 = -1) (n : ℕ) : (latLevel i n).Finite := by
  induction n with
  | zero => simp [latLevel]
  | succ n ih =>
    have h (y : K) (_ : y ∈ latLevel i n) : {x | (latPoly i y).IsRoot x}.Finite := by
      apply Polynomial.finite_setOfPred_isRoot
      intro hz
      have ha : a i 1 1 = y*b i 1 1 := sub_eq_zero.mp
        ((lat_eval i y 1).symm.trans (by rw [hz,eval_zero]))
      have hb : a i (-1) 1 = y*b i (-1) 1 := sub_eq_zero.mp
        ((lat_eval i y (-1)).symm.trans (by rw [hz,eval_zero]))
      unfold a b at ha hb
      have e : (8:K) = 0 := by linear_combination 8*hi - ha + hb
      norm_num at e
    apply (ih.biUnion h).subset
    intro x hx
    obtain ⟨hb,he⟩ := (lat_level_succ hi x n).mp hx
    exact mem_iUnion₂.mpr ⟨latRatio i x,he,(lat_root hi x _).mpr ⟨hb,rfl⟩⟩
end DMM
