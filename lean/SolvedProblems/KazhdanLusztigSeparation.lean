module
public import SolvedProblems.KazhdanLusztigGraphMap

/-! At all simple roots equal to one, the letter eigenvalues still separate distinct endpoints. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

theorem rootValue_injective (x y : W)
    (h : ∀ s, rootValue cs x s = rootValue cs y s) : x = y := by
  by_cases hx : x = 1
  · subst x
    by_contra he
    obtain ⟨s,hs⟩ := cs.exists_rightDescent_of_ne_one (Ne.symm he)
    have hn := height_pos (neg_pos.mpr ((cs.geometricRepresentation_single_neg_iff y s).mpr hs))
    rw [map_neg,neg_pos] at hn
    have hv := h s
    rw [rootValue_one,rootValue,←Complex.ofReal_one,Complex.ofReal_inj] at hv
    linarith
  obtain ⟨i,hi⟩ := cs.exists_rightDescent_of_ne_one hx
  apply mul_right_cancel (b := cs.simple i)
  apply rootValue_injective
  intro s
  rw [rootValue_reflection,rootValue_reflection,h,h]
termination_by cs.length x
decreasing_by exact hi

theorem endpoint_value (v : Fin m → S) (hv : ∀ i, v i ∈ Set.range w) (f : Mask m) (t : S) :
    rootValue cs (endpoint cs v f) t =
      1 + ∑ i, 2 * Complex.cos ((Real.pi:ℂ) / M (v i) t) *
        sites (labels w (M := M)) v f i := by
  induction m with
  | zero => simp [endpoint,rootValue_one]
  | succ m ih =>
    have e := path_root cs w (v ∘ Fin.succ) (fun i => hv i.succ) (f ∘ Fin.succ) (v 0) (hv 0)
    rw [endpoint,step,Fin.sum_univ_succ,site_zero,e]
    simp only [site_succ]
    cases f 0 <;> simp [rootValue_reflection,
      ih (v ∘ Fin.succ) (fun i => hv i.succ) (f ∘ Fin.succ)]
    ring

def weightAt (M : CoxeterMatrix S) (w : Fin n → S) (f : Mask n) (s : Letter w) :=
  total w s (sample M w f)

theorem by_letter (f : Mask n) (a : S → ℂ) :
    (∑ i, a (w i) * sample M w f i) =
      ∑ s : Letter w, a s.val * weightAt M w f s := by
  simp only [weightAt,total,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Letter w)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (symbol w i)]
  · simp [symbol]
  · intro s _ hs
    exact ite_eq_right (fun he => hs (Subtype.ext he.symm))
  simp

theorem endpoint_separation (f g : Mask n)
    (h : ∀ s, weightAt M w f s = weightAt M w g s) :
    endpoint cs w f = endpoint cs w g := by
  apply rootValue_injective cs
  intro t
  rw [endpoint_value cs w w (fun i => ⟨i,rfl⟩),endpoint_value cs w w (fun i => ⟨i,rfl⟩)]
  have e := by_letter (M := M) w f (fun s => 2 * Complex.cos ((Real.pi:ℂ) / M s t))
  have d := by_letter (M := M) w g (fun s => 2 * Complex.cos ((Real.pi:ℂ) / M s t))
  simp_rw [h] at e
  exact congrArg (1 + ·) (e.trans d.symm)

end KLMasks.Moves
