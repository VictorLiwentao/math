import DMM.AnalyticMass
import DMM.LineWeak

/-! A single choice of weak limit for the four coefficients. It agrees
with the distributional derivative on every smooth compact test.
All off-diagonal entries are bounded by the same diagonal mass estimates. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff
variable {t : Patch → ℂ} {p : Patch → Point ℂ} {χ : Patch → ℝ}

abbrev MatrixTest := Patch → Patch → Test → ℂ

def current (t : Patch → ℂ) (p : Patch → Point ℂ) (χ : Patch → ℝ) : MatrixTest :=
  fun a b => weak (entry t p χ a b)

def weight (G φ : Test) (a b : Patch) (x : Patch) := G x * hess φ a b x

def square (T : MatrixTest) (G φ : Test) (a b : Patch) :=
  T a a (weight G φ b b) + T b b (weight G φ a a) -
    T a b (weight G φ b a) - T b a (weight G φ a b)

lemma entry_off (t : Patch → ℂ) (p : Patch → Point ℂ) (χ : Patch → ℝ)
    (a b : Patch) (n : ℕ) (x : Patch) (hx : x ∉ tsupport χ) : entry t p χ a b n x = 0 := by
  have e : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  simp [entry,e]

variable (hp : ∀ y ∈ tsupport χ, PositiveAt t p y)
    (hχ : ContDiff ℝ 2 χ) (hs : HasCompactSupport χ) (hn : ∀ y, 0 ≤ χ y)
include hp hχ hs hn

lemma weak_entry (a b : Patch) (g : Test) (hg : onK (tsupport χ) g) :
    (∀ n, Integrable (fun x => entry t p χ a b n x * g x) volume) ∧
    Tendsto (fun n => ∫ x, entry t p χ a b n x * g x)
      (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (current t p χ a b g)) := by
  obtain ⟨M,hM⟩ := mass_bound hp hχ hs hn a b
  have h := weak_spec hs (entry_integrable hp hχ hs a b) (entry_off t p χ a b) hM g hg
  exact ⟨h.1,h.2.1⟩

lemma weak_derivative (a b : Patch) (g : Test) (hg : ContDiff ℝ 2 g) (hcg : HasCompactSupport g)
    (hsub : tsupport g ⊆ tsupport χ) (hone : ∀ x ∈ tsupport g, χ x = 1) :
    current t p χ a b g = ∫ x, green t p x * hess g a b x := by
  have e (n : ℕ) (x : Patch) :
      entry t p χ a b n x * g x = hess (stageValue t p n) a b x * g x := by
    by_cases hx : x ∈ tsupport g
    · simp [entry,hone x hx]
    · have hx' : g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      rw [hx',mul_zero,mul_zero]
  have h := (weak_entry hp hχ hs hn a b g (fun _ _ => hg.continuous.continuousAt)).2
  simp_rw [e] at h
  exact tendsto_nhds_unique h ((smooth_limit (fun y hy => (hp y (hsub hy)).sm)
    hg hcg a b).mono_left Nat.hyperfilter_le_atTop)

theorem weak_square {φ : Test} (hφ : ContDiff ℝ 2 φ)
    (hone : ∀ x ∈ tsupport φ, χ x = 1)
    (a b : Patch) (hz : ∀ n, (∫ x, green t p x * wedgeHess (stageValue t p n) φ a b x) = 0) :
    square (current t p χ) (green t p) φ a b = 0 := by
  let g := weight (green t p) φ
  have h (i j k l : Patch) := weak_entry hp hχ hs hn i j (g k l)
    (fun x hx => (green_cont (hp x hx).sm.germ).mul (hess_cont hφ.contDiffAt k l))
  have hl := ((((h a a b b).2.add (h b b a a).2).sub (h a b b a).2).sub (h b a a b).2)
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro n
  have i (u v w s : Patch) := (h u v w s).1 n
  have iu : Integrable (fun x => entry t p χ a a n x * g b b x +
      entry t p χ b b n x * g a a x) volume := (i a a b b).add (i b b a a)
  have iv : Integrable (fun x => entry t p χ a a n x * g b b x +
      entry t p χ b b n x * g a a x - entry t p χ a b n x * g b a x) volume :=
    iu.sub (i a b b a)
  dsimp only
  rw [← integral_add (i a a b b) (i b b a a),← integral_sub iu (i a b b a),
    ← integral_sub iv (i b a a b),← hz n]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport φ
  · simp only [entry,hone x hx,ofReal_one,mul_one,g,weight,wedgeHess]
    ring
  · have hh (u v : Patch) := hess_zero hx u v
    simp [g,weight,wedgeHess,hh]

end DMM.BT
