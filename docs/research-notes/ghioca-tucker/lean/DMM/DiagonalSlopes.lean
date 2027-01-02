import DMM.AnalyticSegre
import DMM.TorsionResult
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The two local Lattès coordinates at the fixed point (0,0).
In a punctured neighborhood of zero their ratio tends to the actual
tangent slope. All denominators are checked on that neighborhood. -/
noncomputable section
namespace DMM.TangentCone
open Complex Function Filter Topology
def stretch (i x : ℂ) := (x^2+(-1+2*i)*1^2)^2 / b i x 1

lemma ratio_eq (i x : ℂ) : latRatio i x = x * stretch i x := by
  simp only [latRatio,a,stretch,mul_div_assoc]

lemma b_zero {i : ℂ} (hi : i^2 = -1) : b i 0 1 = -1 := by
  simpa [b] using hi

lemma stretch_zero {i : ℂ} (hi : i^2 = -1) : stretch i 0 = (2+i)^2 := by
  rw [stretch,b_zero hi]
  linear_combination -5*hi

lemma stretch_cont {i : ℂ} (hi : i^2 = -1) : ContinuousAt (stretch i) 0 := by
  apply ContinuousAt.div
  · fun_prop
  · unfold b; fun_prop
  · rw [b_zero hi]; norm_num

def speed (i : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, stretch i ((latRatio i)^[j] x)

lemma speed_eq (i : ℂ) (n : ℕ) (x : ℂ) : (latRatio i)^[n] x = x * speed i n x := by
  induction n with
  | zero => simp [speed]
  | succ n ih =>
    rw [iterate_succ_apply', ratio_eq]
    unfold speed at *
    rw [Finset.prod_range_succ,← mul_assoc,← ih]

lemma lat_zero (i : ℂ) (n : ℕ) : (latRatio i)^[n] 0 = 0 := by
  rw [speed_eq,zero_mul]

lemma lat_cont {i : ℂ} (hi : i^2 = -1) (n : ℕ) : ContinuousAt ((latRatio i)^[n]) 0 := by
  induction n with
  | zero => exact continuousAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    refine ContinuousAt.comp (g := latRatio i) ?_ ih
    rw [lat_zero]
    simp_rw [funext (ratio_eq i)]
    exact continuousAt_id.mul (stretch_cont hi)

lemma speed_limit {i : ℂ} (hi : i^2 = -1) (j : ℕ) :
    Tendsto (speed i j) (𝓝 (0:ℂ)) (𝓝 (((2+i)^2)^j)) := by
  have hc : ContinuousAt (speed i j) 0 := by
    induction j with
    | zero =>
      rw [show speed i 0 = fun _ => 1 by funext; simp [speed]]
      exact continuousAt_const
    | succ k ih =>
      have he : speed i (k+1) = fun x => speed i k x * stretch i ((latRatio i)^[k] x) := by
        funext x
        simp [speed,Finset.prod_range_succ]
      rw [he]
      exact ih.mul ((show ContinuousAt (stretch i) ((latRatio i)^[k] 0) by
        rw [lat_zero]; exact stretch_cont hi).comp (lat_cont hi k))
  have hs : speed i j 0 = ((2+i)^2)^j := by simp [speed,lat_zero,stretch_zero hi]
  rw [← hs]
  exact hc

lemma local_chart {t : ℂ} (ht : BaseFree t) (j : ℕ) :
    ∀ᶠ x in 𝓝 (0:ℂ), (projectiveMap t ht)^[j] (diagonalPoint I x) =
      segChart I ((latRatio I)^[j] x,(latRatio (-I))^[j] x) := by
  have hb (i : ℂ) (hi : i^2 = -1) (k : ℕ) :
      ∀ᶠ x in 𝓝 (0:ℂ), b i ((latRatio i)^[k] x) 1 ≠ 0 := by
    have hc : ContinuousAt (fun y => b i y 1) ((latRatio i)^[k] 0) := by unfold b; fun_prop
    exact (hc.comp (lat_cont hi k)).eventually_ne
      (by simp [lat_zero,b_zero hi])
  induction j with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | succ j ih =>
    filter_upwards [ih,hb I I_sq j,hb (-I) (by rw [neg_sq,I_sq]) j] with x he h₁ h₂
    rw [iterate_succ_apply',he,seg_chart_step ht I_sq h₁ h₂,
      iterate_succ_apply',iterate_succ_apply' (latRatio (-I)) j x]

def direction (j : ℕ) (x : ℂ) := speed (-I) j x / speed I j x

lemma direction_limit (j : ℕ) :
    Tendsto (direction j) (𝓝 (0:ℂ)) (𝓝 ((((2-I)^2)/((2+I)^2))^j)) := by
  rw [div_pow,sub_eq_add_neg]
  exact (speed_limit (i := -I) (by rw [neg_sq,I_sq]) j).div (speed_limit I_sq j)
    (pow_ne_zero _ (pow_ne_zero _ plus_ne))

lemma away_zero (j : ℕ) :
    ∀ᶠ x in 𝓝[≠] (0:ℂ), (latRatio I)^[j] x ≠ 0 ∧
      (latRatio I)^[j] x * direction j x = (latRatio (-I))^[j] x := by
  have e := (speed_limit I_sq j).eventually (eventually_ne_nhds
    (pow_ne_zero _ (pow_ne_zero _ plus_ne)))
  filter_upwards [self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds] with x hx hn
  change x ≠ 0 at hx
  rw [speed_eq,speed_eq (-I)]
  exact ⟨mul_ne_zero hx hn,by rw [direction,mul_assoc,mul_div_cancel₀ _ hn]⟩

lemma outside_eventually {t : ℂ} (ht : BaseFree t) :
    ∀ᶠ u in 𝓝[≠] (0:ℂ), ∃ v : Fin 4 → ℂ, ∃ hv : v ≠ 0, onCurve t (point v) ∧
      q (point v) ≠ 0 ∧ projectiveMap t ht (Projectivization.mk ℂ v hv) = diagonalPoint I u := by
  have hf := diagonal_cofinite_outside ht I
  have e := (hf.sdiff (t := ({0} : Set ℂ))).isClosed.isOpen_compl.mem_nhds
    (x := (0:ℂ)) (by simp)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds e] with x hx he
  by_contra h
  exact he ⟨h,hx⟩
end DMM.TangentCone
