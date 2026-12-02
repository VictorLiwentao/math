module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Dist
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MagnitudeTreeDimension
open Finset

def pathDist {m : ℕ} (i j : Fin (m+1)) := Nat.dist i.val j.val

def starDist {m : ℕ} : Option (Fin m) → Option (Fin m) → ℕ
  | none, none => 0
  | none, some _ | some _, none => 1
  | some i, some j => if i = j then 0 else 2

def Weighting {I : Type*} [Fintype I] (K : I → I → ℝ) (w : I → ℝ) :=
  ∀ i, ∑ j, K i j * w j = 1

/-- All totals of weightings for the exponential similarity matrix. -/
def magnitudeValues {I : Type*} [Fintype I] (d : I → I → ℕ) (t : ℝ) : Set ℝ :=
  {s | ∃ w, Weighting (fun i j => Real.exp (-(t * d i j))) w ∧ ∑ i, w i = s}

def Embeds {I : Type*} (d : I → I → ℕ) (k : ℕ) :=
  ∃ f : I → Fin k → ℝ, ∀ i j, ∑ a, |f i a - f j a| = (d i j : ℝ)

private theorem total_unique {I : Type*} [Fintype I] {K : I → I → ℝ}
    (symm : ∀ i j, K i j = K j i) {w v : I → ℝ}
    (hw : Weighting K w) (hv : Weighting K v) : ∑ i, w i = ∑ i, v i := by
  unfold Weighting at hv hw
  calc
    _ = ∑ i, ∑ j, (K i j * v j) * w i := by simp only [←sum_mul, hv, one_mul]
    _ = ∑ j, ∑ i, (K j i * w i) * v j := by
      rw [sum_comm]
      congr 1
      funext j
      apply sum_congr rfl
      intro i _
      rw [symm i j]
      ring
    _ = _ := by simp only [←sum_mul, hw, one_mul]

private theorem path_weights (q : ℝ) (hq : 0 < 1+q) (m : ℕ) :
    ∃ w, Weighting (fun i j : Fin (m+1) => q ^ pathDist i j) w ∧
      ∑ i, w i = 1 + m * ((1-q)/(1+q)) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, ?_, by simp⟩
    intro i
    have hi : i = 0 := Fin.ext (by omega)
    simp [pathDist, hi]
  | succ m ih =>
    obtain ⟨w, hw, mass⟩ := ih
    let u := fun j : Fin (m+1) => w j - if j = 0 then q/(1+q) else 0
    refine ⟨Fin.cons (1/(1+q)) u, ?_, ?_⟩
    · have update (i : Fin (m+1)) :
          ∑ j, q ^ pathDist i j * u j = 1 - q ^ pathDist i 0 * (q/(1+q)) := by
        simp [u, mul_sub, sum_sub_distrib, mul_ite, hw i]
      intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have row (j : Fin (m+1)) : q ^ pathDist 0 j.succ = q * q ^ pathDist 0 j := by
          simp [pathDist, Nat.dist_zero_left, pow_succ, mul_comm]
        simp_rw [row, mul_assoc, ←mul_sum]
        rw [update]
        simp only [pathDist, Nat.dist_self, pow_zero, one_mul]
        field_simp
        ring
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have row (j : Fin (m+1)) : pathDist a.succ j.succ = pathDist a j :=
          Nat.dist_succ_succ
        simp_rw [row]
        rw [update]
        simp [pathDist, Nat.dist_zero_right, pow_succ]
        ring
    · rw [Fin.sum_univ_succ]
      simp [u, sum_sub_distrib, mass]
      field_simp
      ring

private theorem star_weights (q : ℝ) (hq : 0 < 1+q) (m : ℕ) :
    ∃ w, Weighting (fun i j : Option (Fin m) => q ^ starDist i j) w ∧
      ∑ i, w i = 1 + m * ((1-q)/(1+q)) := by
  let w : Option (Fin m) → ℝ := fun i => i.elim (1 - m*q/(1+q)) (fun _ => 1/(1+q))
  refine ⟨w, ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      simp [Fintype.sum_option, w, starDist]
      field_simp
      ring
    | some i =>
      rw [Fintype.sum_option]
      have row (j : Fin m) : q ^ starDist (some i) (some j) * w (some j) =
          q^2/(1+q) + (if j = i then (1-q^2)/(1+q) else 0) := by
        by_cases h : j = i
        · subst j
          simp [starDist, w]
          field_simp
          ring
        · simp [starDist, w, h, Ne.symm h, div_eq_mul_inv]
      simp_rw [row]
      simp [starDist, w, sum_add_distrib]
      field_simp
      ring
  · simp [w, Fintype.sum_option]
    field_simp
    ring

private theorem magnitude_of_weights {I : Type*} [Fintype I] (d : I → I → ℕ)
    (symm : ∀ i j, d i j = d j i) (t x : ℝ)
    (h : ∃ w, Weighting (fun i j => Real.exp (-t) ^ d i j) w ∧ ∑ i, w i = x) :
    magnitudeValues d t = {x} := by
  have kernel (i j : I) : Real.exp (-(t * d i j)) = Real.exp (-t) ^ d i j := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨w, hw, mass⟩ := h
  ext y
  simp only [magnitudeValues, Set.mem_ofPred_eq, kernel, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (total_unique (fun i j => by rw [symm i j]) hv hw).trans mass
  · rintro rfl
    exact ⟨w, hw, mass⟩

theorem all_scale_magnitude (m : ℕ) (t : ℝ) :
    magnitudeValues (@pathDist m) t = {1 + m * ((1-Real.exp (-t))/(1+Real.exp (-t)))} ∧
    magnitudeValues (@starDist m) t = {1 + m * ((1-Real.exp (-t))/(1+Real.exp (-t)))} := by
  constructor
  · exact magnitude_of_weights _ (fun i j => Nat.dist_comm _ _) _ _ (path_weights _ (by positivity) m)
  · apply magnitude_of_weights _ _ _ _ (star_weights _ (by positivity) m)
    rintro (_|i) (_|j) <;> simp [starDist, eq_comm]

private theorem path_coordinate {m : ℕ} (i j : Fin (m+1)) :
    |(i.val : ℝ) - j.val| = (pathDist i j : ℝ) := by
  rcases le_total i.val j.val with h|h
  · rw [pathDist, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [pathDist, Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem path_dimension {m k : ℕ} (hm : 1 ≤ m) :
    Embeds (@pathDist m) k ↔ 1 ≤ k := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra! h
    obtain rfl : k = 0 := by omega
    let j : Fin (m+1) := ⟨1, by omega⟩
    have := hf 0 j
    simp [pathDist, Nat.dist_zero_left, j] at this
  · intro hk
    let z : Fin k := ⟨0, hk⟩
    refine ⟨fun i a => if a = z then (i.val : ℝ) else 0, fun i j => ?_⟩
    have coord (a : Fin k) :
        |(if a = z then (i.val : ℝ) else 0) - (if a = z then (j.val : ℝ) else 0)| =
          if a = z then |(i.val : ℝ)-j.val| else 0 := by split <;> simp [*]
    simp_rw [coord]
    simpa using path_coordinate i j

private def signedBasis {k : ℕ} (v : Fin k × Bool) (a : Fin k) : ℝ :=
  if a = v.1 then (if v.2 then 1 else -1) else 0

private theorem basis_unit {k : ℕ} (v : Fin k × Bool) : ∑ a, |signedBasis v a| = 1 := by
  have eqn (a : Fin k) : |signedBasis v a| = if a = v.1 then 1 else 0 := by
    rcases v with ⟨c,s⟩
    cases s <;> by_cases h : a = c <;> simp [signedBasis,h]
  simp [eqn]

private theorem basis_sep {k : ℕ} {u v : Fin k × Bool} (ne : u ≠ v) :
    ∑ a, |signedBasis u a - signedBasis v a| = 2 := by
  rcases u with ⟨b,s⟩
  rcases v with ⟨c,t⟩
  by_cases h : b = c
  · subst c
    have diff : s ≠ t := fun st => ne (by rw [st])
    have eqn (a : Fin k) :
        |signedBasis (b,s) a - signedBasis (b,t) a| = if a = b then 2 else 0 := by
      cases s <;> cases t <;> by_cases ha : a = b <;> simp_all [signedBasis] <;> norm_num
    simp [eqn]
  · have eqn (a : Fin k) :
        |signedBasis (b,s) a - signedBasis (c,t) a| =
          (if a = b then 1 else 0) + (if a = c then 1 else 0) := by
      cases s <;> cases t <;> by_cases hb : a = b <;> by_cases hc : a = c <;>
        simp_all [signedBasis]
    simp [eqn, sum_add_distrib]
    norm_num

private theorem star_embed_of_slots {m k : ℕ} (hm : m ≤ 2*k) : Embeds (@starDist m) k := by
  obtain ⟨e : Fin m ↪ Fin k × Bool⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Fin k × Bool) (by simpa [Nat.mul_comm] using hm)
  refine ⟨fun x => x.elim (fun _ => 0) (fun i => signedBasis (e i)), ?_⟩
  rintro (_|i) (_|j)
  · simp [starDist]
  · simpa [starDist] using basis_unit (e j)
  · simpa [starDist] using basis_unit (e i)
  · by_cases h : i = j
    · subst j
      simp [starDist]
    · simpa [starDist, h] using basis_sep (e.injective.ne h)

private theorem slots_of_star_embed {m k : ℕ} (emb : Embeds (@starDist m) k) : m ≤ 2*k := by
  obtain ⟨f, hf⟩ := emb
  let g (i : Fin m) (a : Fin k) := f (some i) a - f none a
  have unit (i : Fin m) : ∑ a, |g i a| = 1 := by simpa [g, starDist] using hf (some i) none
  have sep (i j : Fin m) (h : i ≠ j) : ∑ a, |g i a - g j a| = 2 := by
    simpa [g, starDist, h] using hf (some i) (some j)
  have occupied (i : Fin m) : ∃ a, g i a ≠ 0 := by
    by_contra! h
    have := unit i
    simp [h] at this
  choose a ha using occupied
  let slot (i : Fin m) : Fin k × Bool := (a i, decide (0 < g i (a i)))
  have inject : Function.Injective slot := by
    intro i j eqslot
    by_contra h
    have axis : a i = a j := congrArg Prod.fst eqslot
    have sign : decide (0 < g i (a i)) = decide (0 < g j (a j)) := congrArg Prod.snd eqslot
    rw [←axis] at sign
    have tri (b : Fin k) (_ : b ∈ (univ : Finset (Fin k))) : |g i b - g j b| ≤ |g i b| + |g j b| :=
      abs_sub _ _
    have sums : ∑ b, |g i b - g j b| = ∑ b, (|g i b| + |g j b|) := by
      rw [sep i j h, sum_add_distrib, unit i, unit j]
      norm_num
    have eqn := (sum_eq_sum_iff_of_le tri).mp sums (a i) (mem_univ _)
    have hi := ha i
    have hj := ha j
    rw [←axis] at hj
    by_cases pos : 0 < g i (a i)
    · have pos' : 0 < g j (a i) := by simpa [pos] using sign.symm
      rw [abs_of_pos pos, abs_of_pos pos'] at eqn
      rcases le_total (g i (a i)) (g j (a i)) with le|le
      · rw [abs_of_nonpos (sub_nonpos.mpr le)] at eqn
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr le)] at eqn
        linarith
    · have neg : g i (a i) < 0 := lt_of_le_of_ne (le_of_not_gt pos) hi
      have neg' : g j (a i) < 0 := by
        apply lt_of_le_of_ne _ hj
        simpa [pos] using sign.symm
      rw [abs_of_neg neg, abs_of_neg neg'] at eqn
      rcases le_total (g i (a i)) (g j (a i)) with le|le
      · rw [abs_of_nonpos (sub_nonpos.mpr le)] at eqn
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr le)] at eqn
        linarith
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective slot inject

theorem star_dimension (m k : ℕ) : Embeds (@starDist m) k ↔ (m+1)/2 ≤ k := by
  constructor
  · intro h
    have := slots_of_star_embed h
    omega
  · intro h
    exact star_embed_of_slots (by omega)

/-- For any requested gap, two unit trees on the same number of vertices
have identical magnitude functions and least dimensions differing by that gap. -/
theorem unbounded_ambiguity (gap : ℕ) :
    ∃ m ≥ 2, (∀ t > 0, magnitudeValues (@pathDist m) t = magnitudeValues (@starDist m) t) ∧
      IsLeast {k | Embeds (@pathDist m) k} 1 ∧
      IsLeast {k | Embeds (@starDist m) k} (1 + gap) := by
  let m := 2 * (1+gap)
  have hm : 2 ≤ m := by dsimp [m]; omega
  refine ⟨m, hm, fun t _ => (all_scale_magnitude m t).1.trans (all_scale_magnitude m t).2.symm, ?_, ?_⟩
  · exact ⟨(path_dimension (by omega : 1 ≤ m)).mpr le_rfl, fun _ hk => (path_dimension (by omega : 1 ≤ m)).mp hk⟩
  · have dim : (m+1)/2 = 1+gap := by dsimp [m]; omega
    exact ⟨(star_dimension _ _).mpr dim.le, fun k hk => dim ▸ (star_dimension m k).mp hk⟩

end MagnitudeTreeDimension
