import DMM.TorsionLift
import DMM.Directions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Perfect

/-! Extending an affine polynomial identity across both boundary rulings
of the Segre quadric. The polynomial need not be homogeneous. -/
namespace DMM
open Function Set Topology Filter MvPolynomial Complex

theorem squared_slope_inj :
    Injective (fun n : ℕ => (((2-I)^2)/((2+I)^2))^n) := by
  intro j k h
  change (((2-I)^2)/((2+I)^2))^j = (((2-I)^2)/((2+I)^2))^k at h
  rw [← div_pow,← pow_mul,← pow_mul] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (slope_inj h)

lemma continuous_four_eval (h : Four ℂ) (f : ℂ → Fin 4 → ℂ)
    (hf : ∀ i, Continuous (fun z => f z i)) :
    Continuous (fun z => aeval (f z) h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact continuous_const
  | add p q ih iq =>
    simp only [map_add]
    exact ih.add iq
  | mul_X p n ih =>
    simp only [map_mul,aeval_X]
    exact ih.mul (hf n)

lemma across_zero {g : ℂ → ℂ} (hg : Continuous g) (h : ∀ z : ℂ, z ≠ 0 → g z = 0) :
    ∀ z, g z = 0 := by
  intro z
  exact (closure_minimal (show ({(0:ℂ)}ᶜ : Set ℂ) ⊆ {w | g w = 0} from
    fun w hw => h w hw) (isClosed_eq hg continuous_const)) ((dense_compl_singleton (0:ℂ)) z)

lemma segre_vanishing (h : Four ℂ) (ha : ∀ a x y : ℂ,
    aeval (a • vector (seg I x 1 y 1)) h = 0) (s t u v : ℂ) :
    aeval (vector (seg I s t u v)) h = 0 := by
  have h1 (b : ℂ) (hb : b ≠ 0) (d : ℂ) (hd : d ≠ 0) :
      aeval (vector (seg I s b u d)) h = 0 := by
    have e : (b*d) • vector (seg I (s/b) 1 (u/d) 1) = vector (seg I s b u d) := by
      rw [vector_scale]
      congr 1
      simp only [scaled,seg,Point.mk.injEq]
      refine ⟨?_,?_,?_,?_⟩ <;> field_simp
    rw [← e]
    exact ha _ _ _
  have h2 (b : ℂ) (hb : b ≠ 0) : ∀ d, aeval (vector (seg I s b u d)) h = 0 := by
    apply across_zero _ (h1 b hb)
    apply continuous_four_eval h
    intro i
    fin_cases i <;> simp [vector,seg] <;> fun_prop
  apply across_zero (g := fun b => aeval (vector (seg I s b u v)) h) _
    (fun b hb => h2 b hb v) t
  apply continuous_four_eval h
  intro i
  fin_cases i <;> simp [vector,seg] <;> fun_prop

/-- Surjectivity on the entire affine cone, including the vertex. -/
theorem quadric_segre {p : Point ℂ} (hp : q p = 0) :
    ∃ s t u v : ℂ, seg I s t u v = p := by
  rcases p with ⟨x,y,z,w⟩
  change x*w-y^2-z^2 = 0 at hp
  have e : (y-I*z)*(y+I*z) = x*w := by
    linear_combination -hp - z^2 * I_sq
  by_cases hx : x = 0
  · subst x
    rw [zero_mul] at e
    rcases mul_eq_zero.mp e with ha|ha
    · refine ⟨y,w/2,0,1,?_⟩
      simp only [seg,Point.mk.injEq]
      refine ⟨by ring,by ring,?_,by ring⟩
      linear_combination -I * ha - z * I_sq
    · refine ⟨0,1,y,w/2,?_⟩
      simp only [seg,Point.mk.injEq]
      refine ⟨by ring,by ring,?_,by ring⟩
      linear_combination I * ha - z * I_sq
  · refine ⟨1,(y-I*z)/x,x/2,(y+I*z)/2,?_⟩
    simp only [seg,Point.mk.injEq]
    refine ⟨by ring,by field_simp; ring,?_,?_⟩
    · rw [show (y-I*z)/x*(x/2) = (y-I*z)/2 from by field_simp]
      linear_combination -z * I_sq
    · field_simp
      exact e

/-- Vanishing on the scaled affine Segre chart suffices on the full quadric. -/
theorem quadric_vanishing (h : Four ℂ) (ha : ∀ a x y : ℂ,
    aeval (a • vector (seg I x 1 y 1)) h = 0)
    (v : Fin 4 → ℂ) (hv : q (point v) = 0) : aeval v h = 0 := by
  obtain ⟨a,b,c,d,e⟩ := quadric_segre hv
  have eq : vector (seg I a b c d) = v := by
    rw [e]
    funext i
    fin_cases i <;> rfl
  rw [← eq]
  exact segre_vanishing h ha a b c d

end DMM
