module
public import SolvedProblems.KazhdanLusztigHecke
public import SolvedProblems.KazhdanLusztigNoDown

/-! Coefficient comparisons for the matching rule itself. -/
@[expose] public section
noncomputable section
namespace KLMasks.Character
open scoped Classical
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {n : ℕ} (w : Fin n → S)

theorem endpoint_bruhat (hw : cs.IsReduced (letters w)) (a : Mask n) :
    cs.BruhatLE (endpoint cs w a) (cs.wordProd (letters w)) := by
  induction n with
  | zero => simp [endpoint,letters,cs.bruhatLE_one_iff]
  | succ n ih =>
    have h := ih _ (reduced_prefix cs w hw) (a ∘ Fin.succ)
    have hx := last_ascent cs w hw
    rw [endpoint, step, letters_succ, cs.wordProd_append, cs.wordProd_singleton]
    split
    · exact h.mul_simple_of_not_isRightDescent (w 0) hx
    · exact h.tail (cs.bruhatStep_mul_simple (w 0) (by
        rw [cs.not_isRightDescent_iff.mp hx]
        exact Nat.lt_succ_self _))

theorem mask_degree_bound (hw : cs.IsReduced (letters w)) (a : Mask n) :
    degree cs w a = 0 ∨ degree cs w a + cs.length (endpoint cs w a) < n := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have hr := reduced_prefix cs w hw
    have ih' := ih _ hr (a ∘ Fin.succ)
    let x := endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ)
    have len : cs.length (cs.wordProd (letters (w ∘ Fin.succ))) = n := by
      rw [hr.eq]
      simp [letters]
    have hx := endpoint_bruhat cs _ hr (a ∘ Fin.succ)
    change cs.BruhatLE x _ at hx
    rw [degree,endpoint,step]
    unfold lastDown down
    have hs := cs.length_mul_simple x (w 0)
    by_cases hd : cs.length (x * cs.simple (w 0)) < cs.length x
    · have hne : x ≠ cs.wordProd (letters (w ∘ Fin.succ)) := by
        intro he
        rw [he] at hd
        exact last_ascent cs w hw hd
      have := hx.length_lt_of_ne hne
      right
      rw [len] at this
      unfold x at hd hs this
      cases e : a 0 <;> simp [hd] <;> omega
    · unfold x at hd hs
      cases e : a 0 <;> simp [hd] <;> omega

variable (u : W) [LinearOrder (Moves.Slot w)] (g : Rule.Choice M w)

theorem outside_support (hw : cs.IsReduced (letters w)) (hu : u ∉ subwords cs (letters w))
    (d : ℕ) : (Rule.maskPolynomial cs w g u).coeff d = 0 ∧
      coefficient cs u (cs.wordProd (letters w)) d = 0 := by
  have h := mt (mem_iff_bruhat cs hw u).mpr hu
  refine ⟨?_,support cs _ _ _ h⟩
  have : IsEmpty {a // Rule.Chosen cs w g u d a} := ⟨fun a => by
    have he := (Rule.chosen_grade cs w g u d _ a.property).1
    exact h (he ▸ endpoint_bruhat cs w hw a.val)⟩
  rw [Rule.count_masks,Nat.card_eq_fintype_card,Fintype.card_eq_zero,Nat.cast_zero]

/-- The d = 0 case of MaskIdentity, for all orders, minors and reduced words. -/
theorem constant_identity (hw : cs.IsReduced (letters w)) (hu : u ∈ subwords cs (letters w)) :
    (Rule.maskPolynomial cs w g u).coeff 0 = coefficient cs u (cs.wordProd (letters w)) 0 := by
  rw [Rule.constant_one_of_mem cs w g u hw hu,constant_one cs u _ ((mem_iff_bruhat cs hw u).mp hu)]

theorem high_vanish (hw : cs.IsReduced (letters w)) (d : ℕ) (hpos : 0 < d)
    (hd : n ≤ cs.length u + d) :
    (Rule.maskPolynomial cs w g u).coeff d = 0 ∧
      coefficient cs u (cs.wordProd (letters w)) d = 0 := by
  have hv : cs.length (cs.wordProd (letters w)) = n := by rw [hw.eq]; simp [letters]
  refine ⟨?_, degree_bound cs u _ d hpos (by omega)⟩
  have : IsEmpty {a // Rule.Chosen cs w g u d a} := ⟨fun a => by
    obtain ⟨he,hg⟩ := Rule.chosen_grade cs w g u d _ a.property
    have h := mask_degree_bound cs w hw a.val
    rw [he,hg] at h
    omega⟩
  rw [Rule.count_masks,Nat.card_eq_fintype_card,Fintype.card_eq_zero,Nat.cast_zero]

/-- Complete coefficient equality on the diagonal and on Bruhat covers. -/
theorem short_interval_identity (hw : cs.IsReduced (letters w))
    (hu : u ∈ subwords cs (letters w)) (hgap : n ≤ cs.length u + 1) (d : ℕ) :
    (Rule.maskPolynomial cs w g u).coeff d = coefficient cs u (cs.wordProd (letters w)) d := by
  by_cases h : d = 0
  · subst d
    exact constant_identity cs w u g hw hu
  obtain ⟨ha,hb⟩ := high_vanish cs w u g hw d (by omega) (by omega)
  exact ha.trans hb.symm

end KLMasks.Character
