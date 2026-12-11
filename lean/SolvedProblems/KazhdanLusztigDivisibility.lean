module
public import SolvedProblems.KazhdanLusztigPivot

/-! Simultaneous induction on the word. The extra vanishing condition keeps
track of multiplicity when a reflection occurs more than once. -/
@[expose] public section
noncomputable section
namespace KLMasks.Stalk
open Submodule
open scoped Classical
variable {S W T : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (X₀ : S → T) {n : ℕ}
local notation "R" => MvPolynomial T ℝ
local notation "ρ" => rootPolynomial cs X₀

section
variable (v : Fin (n+1) → S) (a : Mask n) (b : Bool)
local notation "w" => (v ∘ Fin.succ)
local notation "y" => endpoint cs w a
local notation "s" => (v 0)

theorem pivot_step (hp : Pivot cs X₀ w a) (he : Extra cs X₀ w a) :
    Pivot cs X₀ v (prepend b a) := by
  intro F hF hear
  rw [diag_prepend]
  split
  · rename_i hd
    obtain ⟨G,hG,h1,h2⟩ := interpolate cs X₀ v F hF b y
    have hg : Earlier cs w a G :=
      fun f hf hc => (h1 f hf).trans (earlier_slice cs hear f hf hc)
    rw [← h1 a rfl]
    apply he G hG hg y s
    · rw [reflect_self]
      exact of_decide_eq_true hd
    rw [reflect_self]
    exact fun f hf => (h2 f hf).trans (earlier_other cs hear hd f hf)
  · rw [mul_one]
    exact hp _ (table_slice cs X₀ v F hF b) (earlier_slice cs hear)

/-- When the extra reflection interchanges the two last-letter branches,
both branch values are known on the earlier rows. Divide their difference
by the last root before invoking the prefix induction. -/
theorem extra_local (hp : Pivot cs X₀ w a) (he : Extra cs X₀ w a)
    (F : Mask (n+1) → R) (hF : F ∈ tables cs X₀ v) (hear : Earlier cs v (prepend b a) F)
    (hshort : cs.length (step cs (y * cs.simple s) s b) < cs.length (step cs y s b))
    (hz : Vanishes cs v (step cs (y * cs.simple s) s b) F) :
    diag cs X₀ v (prepend b a) * ρ y s ∣ F (prepend b a) := by
  obtain ⟨P,_,Q,hQ,hval⟩ := table_split cs X₀ v F hF
  have fv (f) : F (prepend false f) = P f := by simp [hval]
  have tv (f) : F (prepend true f) = P f + lastRoot cs X₀ v f * Q f := by simp [hval]
  have diff (f) : F (prepend true f) - F (prepend false f) = lastRoot cs X₀ v f * Q f := by
    rw [fv,tv,add_sub_cancel_left]
  have qzero (f) (ht : F (prepend true f) = 0) (hf : F (prepend false f) = 0) : Q f = 0 := by
    have h := (diff f).symm
    rw [ht,hf,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (rootPolynomial_ne cs X₀ _ _)
  cases b
  · simp only [step,Bool.false_eq_true,ite_false] at hz hshort
    have hd : down cs y s = true := decide_eq_true hshort
    have ht (f) (hf : endpoint cs w f = y) : F (prepend true f) = 0 := by
      apply hz
      rw [endpoint_prepend,hf]
      rfl
    have hq : Earlier cs w a Q :=
      fun f hf hc => qzero f (ht f hf) (earlier_slice cs hear f hf hc)
    have hqq : Vanishes cs w (y * cs.simple s) Q := by
      intro f hf
      apply qzero f (earlier_other cs hear hd f hf)
      apply hz
      rw [endpoint_prepend]
      exact hf
    obtain ⟨c,hc⟩ := he Q hQ hq y s (by rw [reflect_self]; exact hshort)
      (by rw [reflect_self]; exact hqq)
    have h := diff a
    rw [ht a rfl,zero_sub,lastRoot,hc] at h
    refine ⟨-c,?_⟩
    rw [diag_prepend,ite_eq_left hd,← neg_neg (F _),h]
    ring
  · simp only [step,ite_true,cs.simple_mul_simple_cancel_right] at hz hshort
    have hd : ¬down cs y s = true := by
      simp only [down,decide_eq_true_eq]
      exact not_lt.mpr hshort.le
    have hf (f) (h : endpoint cs w f = y) : F (prepend false f) = 0 := by
      apply hz
      rw [endpoint_prepend]
      exact h
    have hq : Earlier cs w a Q :=
      fun f h hc => qzero f (earlier_slice cs hear f h hc) (hf f h)
    obtain ⟨c,hc⟩ := hp Q hQ hq
    have h := diff a
    rw [hf a rfl,sub_zero,lastRoot,hc] at h
    refine ⟨c,?_⟩
    rw [diag_prepend,ite_eq_right hd,h]
    ring

theorem extra_step (hin : Function.Injective X₀) (hp : Pivot cs X₀ w a) (he : Extra cs X₀ w a) :
    Extra cs X₀ v (prepend b a) := by
  intro F hF hear x i hshort hz
  by_cases e : reflAt cs x i = reflAt cs y s
  · have hstep : reflAt cs x i * endpoint cs v (prepend b a) =
        step cs (y * cs.simple s) s b := by
      rw [e,endpoint_prepend]
      cases b <;> simp only [step,Bool.false_eq_true,ite_false,ite_true,←mul_assoc,reflect_self]
    rw [hstep,endpoint_prepend] at hshort
    rw [hstep] at hz
    exact dvd_trans (mul_dvd_mul_left _ (root_dvd_of_eq cs X₀ e))
      (extra_local cs X₀ v a b hp he F hF hear hshort hz)
  have hne : reflAt cs x i * y ≠ y * cs.simple s := by
    rw [← reflect_self]
    exact fun h => e (mul_right_cancel h)
  rw [endpoint_prepend] at hshort
  have hl := transfer_inversion cs b (reflection cs x i) hshort hne
  have hslice := he _ (table_slice cs X₀ v F hF b) (earlier_slice cs hear) x i hl
    (vanishes_slice cs hz)
  have h1 := pivot_step cs X₀ v a b hp he F hF hear
  rw [diag_prepend] at h1 ⊢
  split
  · rename_i hd
    rw [ite_eq_left hd] at h1
    obtain ⟨c,hc⟩ := h1
    obtain ⟨d,hdd⟩ := hslice
    have hn : diag cs X₀ w a ≠ 0 := adjusted_diag cs ρ (rootPolynomial_ne cs X₀) w a
    have eq : ρ y s * c = ρ x i * d := by
      apply mul_left_cancel₀ hn
      rw [← mul_assoc,← hc,← mul_assoc,← hdd]
    have hdiv := (root_prime cs X₀ x i).dvd_or_dvd (show ρ x i ∣ ρ y s * c from ⟨d,eq⟩)
    obtain ⟨g,hg⟩ := hdiv.resolve_left (fun h => e (eq_of_root_dvd cs X₀ hin h))
    exact ⟨g,by simp only [hc,hg,mul_assoc]⟩
  · rw [mul_one]
    exact hslice

end

theorem pivot_extra (hin : Function.Injective X₀) (v : Fin n → S) (a : Mask n) :
    Pivot cs X₀ v a ∧ Extra cs X₀ v a := by
  induction n with
  | zero =>
    constructor
    · intro F _ _
      simpa only [diag,adjusted] using (one_dvd (F a))
    intro F _ _ x i h
    simp [endpoint] at h
  | succ n ih =>
    obtain ⟨hp,he⟩ := ih (v ∘ Fin.succ) (a ∘ Fin.succ)
    simpa only [prepend_self] using And.intro
      (pivot_step cs X₀ v (a ∘ Fin.succ) (a 0) hp he)
      (extra_step cs X₀ v (a ∘ Fin.succ) (a 0) hin hp he)

end KLMasks.Stalk
