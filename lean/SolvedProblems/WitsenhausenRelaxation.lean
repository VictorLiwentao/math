module
public import SolvedProblems.WitsenhausenBracket

/-! The real score relaxation and certified bisection. The decision procedure is an explicit input to the search. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set

noncomputable section
variable {B n p : ℕ} {lam σ : ℝ} {A : Set (ℝ → ℝ)}
  (box : ParameterBox lam σ B) (r : Inputs lam σ B)
open scoped ENNReal

structure Family (lam σ : ℝ) (B n : ℕ) (A : Set (ℝ → ℝ)) : Prop where
  sound : ∀ a ∈ A, Relaxed B n a
  covers : ∃ a ∈ A, risk lam σ B n a ≤ (value lam σ).toReal + tau B n^26

include box in
theorem family_of_grid (h : ∀ a, Admissible B n a → a ∈ A)
    (hs : ∀ a ∈ A, Relaxed B n a) : Family lam σ B n A := by
  obtain ⟨d⟩ := catalogue_exists B
  obtain ⟨i,hi,he⟩ := d.cover box n
  exact ⟨hs,_,h _ ((d.exact_list n _).mpr ⟨i,hi,rfl⟩),he⟩

def feasible (r : Inputs lam σ B) (n : ℕ) (A : Set (ℝ → ℝ)) (q : ℚ) : Prop :=
  ∃ a ∈ A, score B n (r.l n) (r.s n) (r.c n) a ≤ q

def Decides (r : Inputs lam σ B) (n : ℕ) (A : Set (ℝ → ℝ)) (test : ℚ → Bool) : Prop :=
  ∀ q, test q = true ↔ feasible r n A q

variable {test : ℚ → Bool} (h : Family lam σ B n A) (ht : Decides r n A test)
include box h

theorem lower_score {a : ℝ → ℝ} (ha : a ∈ A) :
    (value lam σ).toReal ≤ score B n (r.l n) (r.s n) (r.c n) a + tau B n^16 := by
  have he := score_error_relaxed box (h.sound a ha) (r.hc n) (r.hl n) (r.hs n)
  linarith only [(abs_le.mp he).1,risk_ge lam σ B n a]

theorem upper_witness :
    ∃ a ∈ A, score B n (r.l n) (r.s n) (r.c n) a ≤ (value lam σ).toReal + 2*tau B n^16 := by
  obtain ⟨a,ha,he⟩ := h.covers
  have hh := score_error_relaxed box (h.sound a ha) (r.hc n) (r.hl n) (r.hs n)
  exact ⟨a,ha,by linarith only [he,(abs_le.mp hh).2,tau_pow B n (show 16 ≤ 26 by decide)]⟩

include ht

theorem initial :
    test (-1) = false ∧ test ((B:ℚ)^3+1) = true := by
  have htau : tau B n^16 ≤ 1/4 :=
    (tau_pow B n (show 1 ≤ 16 by decide)).trans (by rw [pow_one]; exact tau_small B n)
  constructor
  · apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨a,ha,hs⟩ := (ht _).mp e
    push_cast at hs
    linarith only [lower_score box r h ha,hs,htau,ENNReal.toReal_nonneg (a := value lam σ)]
  apply (ht _).mpr
  obtain ⟨a,ha,hs⟩ := upper_witness box r h
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) (value_upper lam σ)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal box.lam_pos.le,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hv
  have hu : lam*σ^2 ≤ (B:ℝ)^3 := by
    rw [pow_succ' _ 2]
    exact mul_le_mul box.lam_hi (pow_le_pow_left₀ box.sigma.le box.sigma_hi 2)
      (sq_nonneg _) box.pos.le
  refine ⟨a,ha,?_⟩
  push_cast
  linarith only [hs,hv,hu,htau]

theorem bracket_spec :
    let z := bracket B test (rounds B n)
    feasible r n A z.2 ∧ (z.1:ℝ) - 2*tau B n^16 ≤ (value lam σ).toReal ∧
      (value lam σ).toReal ≤ (z.2:ℝ) + tau B n^16 ∧
      (z.2:ℝ) - z.1 ≤ tau B n^16 := by
  intro z
  obtain ⟨hl,hu⟩ := initial box r h ht
  obtain ⟨h₁,h₂,he⟩ := invariant B test hl hu (rounds B n)
  have hz := (ht z.2).mp h₂
  refine ⟨hz,?_,?_,?_⟩
  · obtain ⟨a,ha,he⟩ := upper_witness box r h
    by_contra! e
    have hc := (ht z.1).mpr ⟨a,ha,by linarith only [he,e]⟩
    exact Bool.false_ne_true (h₁.symm.trans hc)
  · obtain ⟨a,ha,he⟩ := hz
    exact (lower_score box r h ha).trans (add_le_add_left he _)
  have hw : z.2 - z.1 ≤ tauQ B n^16 := he.le.trans (rounds_width B n)
  unfold tau
  exact_mod_cast hw

theorem enclosure (hp : p ≤ (n+1)^2) :
    let z := bracket B test (rounds B n)
    let l : ℚ := z.1 - 2*tauQ B n^16
    let u : ℚ := z.2 + tauQ B n^16
    (value lam σ).toReal ∈ Icc (l:ℝ) (u:ℝ) ∧ u-l ≤ (1/2:ℚ)^p ∧
      ∃ a ∈ A, risk lam σ B n a ≤ (value lam σ).toReal + 4*tau B n^16 := by
  obtain ⟨⟨a,ha,he⟩,hl,hu,hw⟩ := bracket_spec box r h ht
  refine ⟨?_,?_,a,ha,?_⟩
  · simp only [mem_Icc,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow]
    exact ⟨hl,hu⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    have hs := output_scale hp B
    unfold tau at hw hs
    linarith only [hw,hs]
  have hs := score_error_relaxed box (h.sound a ha) (r.hc n) (r.hl n) (r.hs n)
  linarith only [(abs_le.mp hs).1,he,hl,hw]

end

end Witsenhausen.Score.Search
