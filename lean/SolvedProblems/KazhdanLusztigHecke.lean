module
public import SolvedProblems.KazhdanLusztigBruhat

/-! Support and normalization of the independent Hecke recursion. -/
@[expose] public section
noncomputable section
namespace KLMasks.Character
open scoped Classical
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

theorem recurse {v : W} (hv : v ≠ 1) :
    ∃ s, cs.IsRightDescent v s ∧
      ∀ u k, let y := v * cs.simple s
             hecke cs v u k = hecke cs y (u * cs.simple s) k +
               hecke cs y u (if cs.IsRightDescent u s then k+1 else k-1) -
               ∑ z ∈ (correction cs y s).attach, hecke cs y z.val 1 * hecke cs z.val u k := by
  refine ⟨_, (cs.exists_rightDescent_of_ne_one hv).choose_spec, fun u k => ?_⟩
  rw [hecke, dite_eq_right hv]

theorem support (v u : W) (k : ℤ) (h : ¬ cs.BruhatLE u v) : hecke cs v u k = 0 := by
  induction v using (measure cs.length).wf.induction generalizing u k with
  | h v ih =>
    by_cases hv : v = 1
    · subst v
      simp [base,cs.bruhatLE_one_iff.mpr.mt h]
    obtain ⟨s,hs,hr⟩ := recurse cs hv
    let y := v * cs.simple s
    have hy : cs.BruhatLE y v := (CoxeterSystem.bruhatStep_mul_simple_of_isRightDescent s hs).bruhatLE
    have hylt : cs.length y < cs.length v := hs
    have h₁ : ¬cs.BruhatLE (u * cs.simple s) y := by
      intro hh
      apply h
      simpa only [cs.simple_mul_simple_cancel_right] using
        ((hh.trans hy).mul_simple_of_isRightDescent s hs)
    have h₂ : ¬cs.BruhatLE u y := fun e => h (e.trans hy)
    rw [hr]
    rw [ih y hylt _ _ h₁, ih y hylt _ _ h₂, Finset.sum_eq_zero]
    · ring
    intro z _
    have hz := ((mem_correction cs y s z.val).mp z.property).1
    rw [ih z.val (lt_of_le_of_lt hz.length_le hylt) _ _ (fun e => h₂ (e.trans hz)),mul_zero]

theorem leading (v u : W) (k : ℤ) (hk : (cs.length v : ℤ) - cs.length u ≤ k) :
    hecke cs v u k = if k = (cs.length v : ℤ) - cs.length u ∧ cs.BruhatLE u v then 1 else 0 := by
  induction v using (measure cs.length).wf.induction generalizing u k with
  | h v ih =>
    by_cases h : cs.BruhatLE u v
    case neg => simp [h, support cs v u k h]
    simp only [and_iff_left h]
    by_cases hv : v = 1
    · subst v
      have := cs.bruhatLE_one_iff.mp h
      simp [this,base]
    obtain ⟨s,hs,hr⟩ := recurse cs hv
    let y := v * cs.simple s
    have hylt : cs.length y < cs.length v := hs
    have hy : cs.length y + 1 = cs.length v := cs.isRightDescent_iff.mp hs
    have higher (z a : W) (i : ℤ) (hlt : cs.length z < cs.length v)
        (hi : (cs.length z : ℤ) - cs.length a < i) :
        hecke cs z a i = 0 := by
      rw [ih z hlt a i hi.le,ite_eq_right (fun e => hi.ne' e.1)]
    have vanish : (∑ z ∈ (correction cs y s).attach,
        hecke cs y z.val 1 * hecke cs z.val u k) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      have hz := ((mem_correction cs y s z.val).mp z.property).1.length_le
      rw [higher z.val u k (lt_of_le_of_lt hz hylt) (by omega),mul_zero]
    rw [hr]
    rw [vanish,sub_zero]
    by_cases hu : cs.IsRightDescent u s
    · have he := cs.isRightDescent_iff.mp hu
      have hb : cs.BruhatLE (u * cs.simple s) y :=
        (h.mul_simple_of_isRightDescent s hs).bruhatLE_mul_simple
          (cs.isRightDescent_iff_not_isRightDescent_mul.mp hu)
      rw [ite_eq_left hu, higher y u (k+1) hylt (by omega), add_zero,
        ih y hylt _ _ (by omega)]
      simp only [and_iff_left hb]
      split <;> split <;> first | rfl | omega
    · have he := cs.not_isRightDescent_iff.mp hu
      have hb : cs.BruhatLE u y := h.bruhatLE_mul_simple hu
      rw [ite_eq_right hu, higher y (u * cs.simple s) k hylt (by omega), zero_add,
        ih y hylt _ _ (by omega)]
      simp only [and_iff_left hb]
      split <;> split <;> first | rfl | omega

theorem constant_one (u v : W) (h : cs.BruhatLE u v) : coefficient cs u v 0 = 1 := by
  simp only [coefficient, Nat.cast_zero, mul_zero, sub_zero]
  rw [leading cs v u _ le_rfl, ite_eq_left ⟨rfl,h⟩]

/-- The correction sum removes exactly the spurious constant term in a
descending column. All remaining off-diagonal powers are strictly positive. -/
theorem triangular (v u : W) (k : ℤ) (hk : k ≤ 0) :
    hecke cs v u k = if u = v ∧ k = 0 then 1 else 0 := by
  induction v using (measure cs.length).wf.induction generalizing u k with
  | h v ih =>
    by_cases hv : v = 1
    · subst v
      exact base cs u k
    obtain ⟨s,hs,hr⟩ := recurse cs hv
    let y := v * cs.simple s
    have hylt : cs.length y < cs.length v := hs
    have diag (z : ↥(correction cs y s)) :
        hecke cs z.val u k = if u = z.val ∧ k = 0 then 1 else 0 :=
      ih z.val (lt_of_le_of_lt ((mem_correction cs y s z.val).mp z.property).1.length_le hylt)
        u k hk
    have cancel : hecke cs y u (if cs.IsRightDescent u s then k+1 else k-1) =
        ∑ z ∈ (correction cs y s).attach, hecke cs y z.val 1 * hecke cs z.val u k := by
      by_cases h : u ∈ correction cs y s ∧ k = 0
      · obtain ⟨hu,rfl⟩ := h
        have hdes := ((mem_correction cs y s u).mp hu).2
        rw [Finset.sum_eq_single_of_mem (⟨u,hu⟩ : ↥(correction cs y s)) (Finset.mem_attach _ _)]
        · rw [diag]
          simp [hdes]
        intro z _ hz
        have hne : u ≠ z.val := fun e => hz (Subtype.ext e.symm)
        rw [diag,ite_eq_right (fun e => hne e.1),mul_zero]
      rw [Finset.sum_eq_zero]
      · by_cases hd : cs.IsRightDescent u s
        · rw [ite_eq_left hd]
          by_cases h0 : k = 0
          · exact support cs y u _ (fun e => h ⟨(mem_correction cs y s u).mpr ⟨e,hd⟩,h0⟩)
          have hne : u ≠ y := by
            rintro rfl
            exact (cs.isRightDescent_iff_not_isRightDescent_mul.mp hs) hd
          rw [ih y hylt u _ (by omega),ite_eq_right (fun e => hne e.1)]
        · rw [ite_eq_right hd, ih y hylt u _ (by omega),ite_eq_right (fun e => by omega)]
      intro z _
      rw [diag,ite_eq_right (fun e : u = z.val ∧ k = 0 => h ⟨e.1.symm ▸ z.property,e.2⟩),mul_zero]
    rw [hr,cancel,add_sub_cancel_right,ih y hylt _ _ hk]
    simp [y]

theorem degree_bound (u v : W) (d : ℕ) (hd : 0 < d)
    (h : cs.length v ≤ cs.length u + 2*d) : coefficient cs u v d = 0 := by
  rw [coefficient, triangular cs v u _ (by omega), ite_eq_right]
  rintro ⟨rfl,hk⟩
  omega

end KLMasks.Character
