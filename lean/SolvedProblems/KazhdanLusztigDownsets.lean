module
public import SolvedProblems.KazhdanLusztigBruhat

/-! Deleting descents is possible in a fixed endpoint fiber. In fact we
can also lower the endpoint in Bruhat order. Reading the word backwards,
each down indicator prescribes the longer or shorter of two prefixes. -/
@[expose] public section
noncomputable section
namespace KLMasks.Rule
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

private theorem prefix_lower {x y : W} {s : S} {a : Bool}
    (h : cs.BruhatLE x (step cs y s a)) (hx : ¬ cs.IsRightDescent x s) :
    cs.BruhatLE x y := by
  cases a
  · exact h
  · have h' := h.bruhatLE_mul_simple hx
    simpa [step,cs.simple_mul_simple_cancel_right] using h'

private theorem lower_step {x y : W} {s : S} {a D : Bool}
    (h : cs.BruhatLE x (step cs y s a)) (hD : D = true → down cs y s = true) :
    ∃ z b, cs.BruhatLE z y ∧ step cs z s b = x ∧ down cs z s = D := by
  have ascend (t : W) (ht : ¬cs.IsRightDescent t s) : down cs t s = false := by
    unfold down
    exact decide_eq_false ht
  have descend (t : W) (ht : cs.IsRightDescent t s) : down cs t s = true := by
    unfold down
    exact decide_eq_true ht
  have to_y (hy : cs.IsRightDescent y s) : cs.BruhatLE x y := by
    cases a
    · exact h
    · exact h.tail (CoxeterSystem.bruhatStep_mul_simple_of_isRightDescent s hy)
  cases D
  · by_cases hx : cs.IsRightDescent x s
    · have h' : cs.BruhatLE (x * cs.simple s) (step cs y s a) :=
        (CoxeterSystem.bruhatStep_mul_simple_of_isRightDescent s hx).bruhatLE.trans h
      have hs := cs.isRightDescent_iff_not_isRightDescent_mul.mp hx
      exact ⟨_,true,prefix_lower cs h' hs,by simp [step,cs.simple_mul_simple_cancel_right],
        ascend _ hs⟩
    · exact ⟨x,false,prefix_lower cs h hx,rfl,ascend _ hx⟩
  · have hy : cs.IsRightDescent y s := of_decide_eq_true (p := cs.length (y * cs.simple s) < cs.length y) (hD rfl)
    by_cases hx : cs.IsRightDescent x s
    · exact ⟨x,false,to_y hy,rfl,descend _ hx⟩
    · exact ⟨_,true,(to_y hy).mul_simple_of_isRightDescent s hy,
        by simp [step,cs.simple_mul_simple_cancel_right],by rw [flip,ascend _ hx]; rfl⟩

variable {n : ℕ} (w : Fin n → S)

theorem lower_descents (a D : Mask n) (x : W) (hx : cs.BruhatLE x (endpoint cs w a))
    (hD : ∀ i, D i = true → descents cs w a i = true) :
    ∃ b, endpoint cs w b = x ∧ descents cs w b = D := by
  induction n generalizing x with
  | zero =>
    have he := cs.bruhatLE_one_iff.mp (show cs.BruhatLE x 1 from hx)
    exact ⟨a,he.symm,Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [endpoint] at hx
    obtain ⟨z,c,hz,he,hd⟩ := lower_step cs (D := D 0) hx (by
      simpa [descents,lastDown] using hD 0)
    obtain ⟨b,hb,hb'⟩ := ih (w ∘ Fin.succ) (a ∘ Fin.succ) (D ∘ Fin.succ) z hz
      (fun i h => by simpa [descents] using (hD i.succ h))
    have tail : (Fin.cons (α := fun _ => Bool) c b) ∘ Fin.succ = b := by funext i; simp
    refine ⟨Fin.cons c b,?_,?_⟩
    · rw [endpoint,tail,hb,Fin.cons_zero,he]
    · rw [descents,lastDown,tail,hb,hb',hd]
      funext i
      cases i using Fin.cases <;> simp

theorem delete_descents (a D : Mask n)
    (hD : ∀ i, D i = true → descents cs w a i = true) :
    ∃ b : Fiber cs w (endpoint cs w a), descents cs w b = D := by
  obtain ⟨b,hb,hd⟩ := lower_descents cs w a D _ (cs.bruhatLE_refl _) hD
  exact ⟨⟨b,hb⟩,hd⟩

end KLMasks.Rule
