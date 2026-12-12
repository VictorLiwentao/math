module
public import SolvedProblems.KazhdanLusztigComparison
public import SolvedProblems.KazhdanLusztigTauGeometric

/-! Coxeter support and the Hecke recursion on words with distinct letters. -/
@[expose] public section
noncomputable section
namespace KLMasks.Character
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W)

theorem simple_injective : Function.Injective cs.simple := by
  intro i j h
  by_contra e
  have he := congrArg (fun v => cs.geometricRepresentation v (Finsupp.single i 1) i) h
  simp only [cs.geometricRepresentation_simple,M.geometricReflection_apply_single_self,
    M.geometricReflection_apply_apply_of_ne e,Finsupp.neg_apply,Finsupp.single_eq_same] at he
  norm_num at he

theorem generator_mem {a : List S} {s : S}
    (h : cs.BruhatLE (cs.simple s) (cs.wordProd a)) : s ∈ a := by
  obtain ⟨l,hl,e,k⟩ := h.exists_sublist_wordProd_eq_length_eq a rfl
  rw [cs.length_simple] at k
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp k
  rw [cs.wordProd_singleton] at e
  obtain rfl := simple_injective cs e
  exact List.singleton_sublist.mp hl

theorem descent_mem {a : List S} {s : S} {u : W}
    (h : cs.BruhatLE u (cs.wordProd a)) (hd : cs.IsRightDescent u s) : s ∈ a := by
  have hs := (cs.one_bruhatLE u).mul_simple_of_isRightDescent s hd
  rw [one_mul] at hs
  exact generator_mem cs (hs.trans h)

theorem peel_distinct {a : List S} (ha : cs.IsReduced a) (hn : a.Nodup)
    {s : S} (hd : cs.IsRightDescent (cs.wordProd a) s) :
    ∃ b, cs.IsReduced b ∧ b.Nodup ∧ s ∉ b ∧ cs.wordProd b = cs.wordProd a * cs.simple s := by
  have hl := (CoxeterSystem.bruhatStep_mul_simple_of_isRightDescent s hd).bruhatLE
  obtain ⟨b,hb,he,hk⟩ := hl.exists_sublist_wordProd_eq_length_eq a rfl
  refine ⟨b,by rw [CoxeterSystem.IsReduced,he,hk],hn.sublist hb,?_,he⟩
  intro hs
  have sub : a.toFinset ⊆ b.toFinset := by
    intro i hi
    have hh := cs.bruhatLE_wordProd_of_sublist ha (List.singleton_sublist.mpr
      (List.mem_toFinset.mp hi))
    rw [cs.wordProd_singleton] at hh
    have e : cs.wordProd (b ++ [s]) = cs.wordProd a := by
      rw [cs.wordProd_append,cs.wordProd_singleton,he,cs.simple_mul_simple_cancel_right]
    rw [←e] at hh
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp (generator_mem cs hh) with h|h
    · exact h
    rwa [List.mem_singleton.mp h]
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup hn,hk,←ha.eq] at h
  exact (not_le_of_gt hd) h

theorem no_correction {b : List S} {s : S} (hs : s ∉ b) :
    correction cs (cs.wordProd b) s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hu,hd⟩ := (mem_correction cs _ _ _).mp hz
  exact hs (descent_mem cs hu hd)

theorem distinct_vanish (a : List S) (ha : cs.IsReduced a) (hn : a.Nodup)
    (u : W) (d : ℕ) (hd : 0 < d) : coefficient cs u (cs.wordProd a) d = 0 := by
  by_cases hv : cs.wordProd a = 1
  · rw [hv]
    exact degree_bound cs _ _ d hd (by simp)
  obtain ⟨s,hs,he⟩ := recurse cs hv
  obtain ⟨b,hb,hb',hbs,eb⟩ := peel_distinct cs ha hn hs
  have hy := cs.isRightDescent_iff.mp hs
  rw [←eb] at hy
  unfold coefficient
  rw [he]
  rw [←eb,no_correction cs hbs]
  simp only [Finset.attach_empty,Finset.sum_empty,sub_zero]
  by_cases h : cs.IsRightDescent u s
  · have h' := cs.isRightDescent_iff.mp h
    rw [support cs (cs.wordProd b) u _ (fun hx => hbs (descent_mem cs hx h)),add_zero]
    have hh := distinct_vanish b hb hb' (u * cs.simple s) d hd
    unfold coefficient at hh
    convert hh using 2
    omega
  have hu := cs.isRightDescent_iff_not_isRightDescent_mul.mpr
    (show ¬cs.IsRightDescent (u * cs.simple s * cs.simple s) s by
      rwa [cs.simple_mul_simple_cancel_right])
  have h' := cs.not_isRightDescent_iff.mp h
  rw [support cs (cs.wordProd b) (u * cs.simple s) _ (fun hx => hbs (descent_mem cs hx hu)),
    zero_add,ite_eq_right h]
  have hh := distinct_vanish b hb hb' u d hd
  unfold coefficient at hh
  convert hh using 2
  omega
termination_by cs.length (cs.wordProd a)
decreasing_by all_goals rw [eb]; exact hs

variable (w : Fin n → S)

theorem distinct_reduced (hn : (letters w).Nodup) : cs.IsReduced (letters w) := by
  induction n with
  | zero => simp [CoxeterSystem.IsReduced,letters]
  | succ n ih =>
    rw [letters_succ,List.nodup_append] at hn
    have hr := ih (w ∘ Fin.succ) hn.1
    have h : ¬cs.IsRightDescent (cs.wordProd (letters (w ∘ Fin.succ))) (w 0) :=
      fun hd => hn.2.2 _ (descent_mem cs (cs.bruhatLE_refl
        (cs.wordProd (letters (w ∘ Fin.succ)))) hd) _ (by simp) rfl
    rw [letters_succ,CoxeterSystem.IsReduced,cs.wordProd_append,cs.wordProd_singleton,
      cs.not_isRightDescent_iff.mp h,hr.eq,List.length_append,List.length_singleton]

theorem distinct_degree (hn : (letters w).Nodup) (a : Mask n) : degree cs w a = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [letters_succ,List.nodup_append] at hn
    have h := endpoint_bruhat cs (w ∘ Fin.succ) (distinct_reduced cs _ hn.1) (a ∘ Fin.succ)
    have hd : ¬cs.IsRightDescent (endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ)) (w 0) :=
      fun hs => hn.2.2 _ (descent_mem cs h hs) _ (by simp) rfl
    unfold CoxeterSystem.IsRightDescent at hd
    rw [degree,ih _ hn.1]
    simp [lastDown,down,hd]

/-- Every coefficient, with no bound on the number of letters or the
length gap, whenever the word has pairwise distinct generators. -/
theorem distinct_identity (hn : (letters w).Nodup) (u : W)
    [LinearOrder (Moves.Slot w)] (g : Rule.Choice M w) (d : ℕ) :
    (Rule.maskPolynomial cs w g u).coeff d = coefficient cs u (cs.wordProd (letters w)) d := by
  have hr := distinct_reduced cs w hn
  by_cases hu : u ∈ subwords cs (letters w)
  · rcases Nat.eq_zero_or_pos d with rfl|hd
    · exact constant_identity cs w u g hr hu
    have : IsEmpty {a // Rule.Chosen cs w g u d a} := ⟨fun a => by
      have he := (Rule.chosen_grade cs w g u d _ a.property).2
      rw [distinct_degree cs w hn] at he
      exact hd.ne he⟩
    rw [Rule.count_masks,Nat.card_eq_fintype_card,Fintype.card_eq_zero,Nat.cast_zero,
      distinct_vanish cs _ hr hn u d hd]
  obtain ⟨ha,hb⟩ := outside_support cs w u g hr hu d
  exact ha.trans hb.symm

end KLMasks.Character
