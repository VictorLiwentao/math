module

public import SolvedProblems.CantorProfileCovers
public import Mathlib.Data.Nat.Nth

@[expose] public section
noncomputable section
namespace CantorProfile
open Set Finset Filter Topology Real MeasureTheory Metric
open scoped Classical ENNReal NNReal

def encodeReal (P : Set ℕ) (d : Branch) := Real.ofDigits (masked P d)
def binary (b : Bool) : Fin 2 := if b then 1 else 0
def readDigits (P : Set ℕ) (d : Branch) : ℕ→Fin 2 := fun j=>binary (d (Nat.nth (·∈P) j))
def readReal (P : Set ℕ) (d : Branch) := Real.ofDigits (readDigits P d)

theorem count_nat (P : Set ℕ) (n : ℕ) : count P n=Nat.count (·∈P) n := by
  simp [count,active,Nat.count_eq_card_filter_range]

theorem decoded_range {P : Set ℕ} (hp : P.Infinite) : Set.Ico 0 1⊆Set.range (readReal P) := by
  intro x hx
  let v:=Real.digits x 2
  let d (i : ℕ) : Bool := decide (v (Nat.count (·∈P) i)=1)
  refine ⟨d,?_⟩
  have eq : readDigits P d=v := by
    funext j
    simp only [readDigits,d,Nat.count_nth_of_infinite (p:=(·∈P)) hp]
    generalize v j=z;fin_cases z <;> rfl
  rw [readReal,eq];exact Real.ofDigits_digits (by decide) hx

theorem weight_next (P : Set ℕ) (k : ℕ) : weight P k≤2*weight P (k+1) := by
  have z : (2⁻¹:ℝ)^(count P k+1)≤weight P (k+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (count_step P k)
  rw [pow_succ] at z;change _≤2*_;unfold weight at *;linarith

/-- At the first differing ternary digit the open middle third separates the
two possible continuations, including their endpoints. -/
theorem first_separation {a b : ℕ→Fin 3} {n : ℕ}
    (before : ∀i < n,a i=b i) (ha : a n=0) (hb : b n=2) :
    mesh (n+1)≤Real.ofDigits b-Real.ofDigits a := by
  have eq : (∑i∈range n,Real.ofDigitsTerm a i)=(∑i∈range n,Real.ofDigitsTerm b i):=
    sum_congr rfl fun i hi=>by simp [Real.ofDigitsTerm,before i (mem_range.mp hi)]
  have l:=Real.ofDigits_nonneg (fun i=>b (i+(n+1)))
  have u:=Real.ofDigits_le_one (fun i=>a (i+(n+1)))
  have p : 0≤mesh (n+1):=by unfold mesh;positivity
  rw [Real.ofDigits_eq_sum_add_ofDigits a (n+1),Real.ofDigits_eq_sum_add_ofDigits b (n+1),
    sum_range_succ,sum_range_succ,eq]
  simp only [Real.ofDigitsTerm,ha,hb,Fin.val_zero,Fin.isValue,Nat.cast_zero,zero_mul,
    Fin.val_ofNat,show 2%3=2 by decide,Nat.cast_ofNat]
  rw [show ((3:ℝ)^(n+1))⁻¹=mesh (n+1) by simp [mesh]]
  norm_num only [show ((2:Fin 3):ℕ)=2 by decide,Nat.cast_ofNat]
  linarith [mul_nonneg p l,mul_le_mul_of_nonneg_left u p]

theorem first_gap {P : Set ℕ} {d e : Branch} {n : ℕ}
    (before : ∀i < n,masked P d i=masked P e i) (ne : masked P d n≠masked P e n) :
    mesh (n+1)≤|encodeReal P d-encodeReal P e| := by
  have vals (a : Branch) : masked P a n=0 ∨ masked P a n=2 := by
    by_cases h:n∈P <;> cases v:a n <;> simp [masked,h,v,ternary]
  rcases vals d with x|x <;> rcases vals e with y|y
  · exact False.elim (ne (x.trans y.symm))
  · rw [abs_sub_comm];exact (first_separation before x y).trans (le_abs_self _)
  · exact (first_separation (fun i hi=>(before i hi).symm) y x).trans (le_abs_self _)
  · exact False.elim (ne (x.trans y.symm))

theorem read_prefix {P : Set ℕ} (hp : P.Infinite) {d e : Branch} {n : ℕ}
    (before : ∀i < n,masked P d i=masked P e i) :
    |readReal P d-readReal P e|≤weight P n := by
  have pref (j : ℕ) (hj : j < count P n) : readDigits P d j=readDigits P e j := by
    rw [count_nat] at hj
    let i:=Nat.nth (·∈P) j
    have im : i∈P := Nat.nth_mem_of_infinite (p:=(·∈P)) hp j
    have z:=before i (Nat.nth_lt_of_lt_count hj)
    simp only [masked,im,ite_true] at z
    change binary (d i)=binary (e i)
    cases hd:d i <;> cases he:e i <;> simp_all [ternary]
  simpa [readReal,weight] using Real.abs_ofDigits_sub_ofDigits_le pref

theorem read_modulus {P : Set ℕ} (hp : P.Infinite) (d e : Branch) :
    |readReal P d-readReal P e|≤2*gauge P |encodeReal P d-encodeReal P e| := by
  by_cases h:∃n,masked P d n≠masked P e n
  · let k:=Nat.find h
    have pre : ∀i < k,masked P d i=masked P e i := fun i hi=>not_not.mp (Nat.find_min h hi)
    have radius:=first_gap pre (Nat.find_spec h)
    exact (read_prefix hp pre).trans ((weight_next P k).trans
      (mul_le_mul_of_nonneg_left ((gauge_mesh_lower P (k+1)).trans (gauge_mono P radius)) (by norm_num)))
  · push_neg at h
    have le0 : |readReal P d-readReal P e|≤0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (weight_limit hp) (fun n=>read_prefix hp (fun i _=>h i))
    linarith [gauge_nonneg P |encodeReal P d-encodeReal P e|]

def sourceMass (P : Set ℕ) : OuterMeasure ℝ :=
  OuterMeasure.map (encodeReal P) (OuterMeasure.comap (readReal P) (volume : Measure ℝ).toOuterMeasure)

theorem mass_image (P : Set ℕ) (U : Set ℝ) :
    sourceMass P U=volume (readReal P '' (encodeReal P ⁻¹' U)) := rfl

theorem mass_bound {P : Set ℕ} (hp : P.Infinite) (U : Set ℝ) (hf : ediam U≠⊤) :
    sourceMass P U≤2*gaugeCost P (ediam U) := by
  rw [mass_image]
  apply (Real.volume_le_diam _).trans
  apply ediam_le
  rintro _ ⟨d,hd,rfl⟩ _ ⟨e,he,rfl⟩
  have b:=edist_le_ediam_of_mem (show encodeReal P d∈U from hd) (show encodeReal P e∈U from he)
  have small:=ENNReal.toReal_mono hf b
  rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg,Real.dist_eq] at small
  have z:=(read_modulus hp d e).trans (mul_le_mul_of_nonneg_left (gauge_mono P small) (by norm_num))
  rw [edist_dist,Real.dist_eq,gaugeCost,if_neg hf,←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal z

theorem fiber_positive {P : Set ℕ} (hp : P.Infinite) : 0 < H P (fiber P) := by
  have bd : ((2:ℝ≥0∞)⁻¹ • sourceMass P)≤OuterMeasure.mkMetric (gaugeCost P) :=
    OuterMeasure.le_mkMetric _ _ 1 (by norm_num) (by
      intro U hU
      have fin : ediam U≠⊤ := ne_top_of_le_ne_top (by norm_num : (1:ℝ≥0∞)≠⊤) hU
      change (2:ℝ≥0∞)⁻¹*sourceMass P U≤_
      exact (mul_le_mul_right (mass_bound hp U fin) _).trans (by rw [←mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]))
  have mass : (1:ℝ≥0∞)≤sourceMass P (fiber P) := by
    rw [mass_image]
    have inc : Set.Ico 0 1⊆readReal P '' (encodeReal P ⁻¹' fiber P) := by
      intro x hx;obtain ⟨d,rfl⟩:=decoded_range hp hx
      exact ⟨d,⟨d,rfl⟩,rfl⟩
    simpa [Real.volume_Ico] using measure_mono (μ:=volume) inc
  have z:=bd (fiber P)
  change (2:ℝ≥0∞)⁻¹*sourceMass P (fiber P)≤OuterMeasure.mkMetric (gaugeCost P) (fiber P) at z
  change 0 < Measure.mkMetric (gaugeCost P) (fiber P)
  rw [←Measure.coe_toOuterMeasure,Measure.mkMetric_toOuterMeasure]
  exact (ENNReal.mul_pos (by norm_num) (ne_of_gt (zero_lt_one.trans_le mass))).trans_le z

end CantorProfile
