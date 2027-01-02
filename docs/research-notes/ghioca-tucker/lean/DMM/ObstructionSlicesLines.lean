import DMM.ObstructionSlicesGeometry

/-! Distinctness of the diagonal curves without any topology. The
opposite product isogeny takes the next diagonal curve back to the
previous one. Equality would therefore force equality of two different
CM actions. -/
namespace DMM.CM
open Set Function
noncomputable section

lemma cm_ab : Function.Commute αCM βCM := by
  intro x
  rw [αCM_apply (βCM x),βCM_apply (αCM x),βCM_apply,αCM_apply,map_sub,map_add,map_add,map_add]
  abel

lemma lines_back (j : ℕ) :
    torus βCM αCM '' Set.range (diagDir αCM βCM (j+1)) = Set.range (diagDir αCM βCM j) := by
  rw [← Set.range_comp]
  have e : torus βCM αCM ∘ diagDir αCM βCM (j+1) =
      diagDir αCM βCM j ∘ βCM ∘ αCM := by
    funext x
    apply Prod.ext
    · change βCM (αCM^[j+1] x) = αCM^[j] (βCM (αCM x))
      rw [iterate_succ_apply,cm_ab.symm.iterate_right j]
    · change αCM (βCM^[j+1] x) = βCM^[j] (βCM (αCM x))
      rw [iterate_succ_apply,cm_ab.iterate_right j,cm_ab x]
  rw [e,Set.range_comp,Set.range_eq_univ.mpr (βCM_surj.comp αCM_surj),image_univ]

lemma lines_back_iter (j k : ℕ) :
    (torus βCM αCM)^[k] '' Set.range (diagDir αCM βCM (j+k)) =
      Set.range (diagDir αCM βCM j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ,image_comp,← Nat.add_assoc,lines_back,ih]

theorem diag_images_injective :
    Injective (fun j => Set.range (diagDir αCM βCM j)) := by
  have step {j k : ℕ} (h : j < k)
      (e : Set.range (diagDir αCM βCM j) = Set.range (diagDir αCM βCM k)) : False := by
    have zero := lines_back_iter 0 j
    rw [zero_add,e] at zero
    have ret := lines_back_iter (k-j) j
    rw [Nat.sub_add_cancel h.le] at ret
    have eq := ret.symm.trans zero
    apply cm_unequal JCM_sq αCM_apply βCM_apply αCM_kernel (Nat.sub_pos_of_lt h)
    funext x
    obtain ⟨y,hy⟩ := eq.subset (show diagDir αCM βCM (k-j) x ∈ Set.range (diagDir αCM βCM (k-j)) from ⟨x,rfl⟩)
    exact (congrArg Prod.fst hy).symm.trans (congrArg Prod.snd hy)
  intro j k e
  rcases lt_trichotomy j k with h|h|h
  · exact (step h e).elim
  · exact h
  · exact (step h e.symm).elim

theorem cmLines_injective {n : ℕ} (hn : 0 < n) : Injective (cmLines n) := by
  intro i j e
  exact Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel (diag_images_injective e))

/-- A finite translation orbit of sets gives a simultaneous period
via a factorial multiple. -/
lemma periods_of_finite_translates {T : Type*} [AddCommGroup T] (V : Set T)
    (C : Set (Set T)) (hc : C.Finite) (x : T)
    (h : ∀ k : ℕ, (fun y => y + k • x) ⁻¹' V ∈ C) :
    C.ncard.factorial • x ∈ periods V := by
  let I := Fin (C.ncard+1)
  let P (i : I) := (fun y => y + i.val • x) ⁻¹' V
  obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_ncard_lt_of_maps_to
    (s := (univ : Set I)) (t := C) (f := P) (by simp [I]) (fun i _ => h i.val) hc
  have step {i j : I} (lt : i < j) (e : P i = P j) :
      C.ncard.factorial • x ∈ periods V := by
    have lt' : i.val < j.val := lt
    have le : j.val - i.val ≤ C.ncard := by have h := j.isLt; omega
    obtain ⟨b,hb⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt lt') le
    have per : j.val • x - i.val • x ∈ periods V := by
      intro y
      have equiv := Set.ext_iff.mp e (y - i.val • x)
      change y - i.val • x + i.val • x ∈ V ↔ y - i.val • x + j.val • x ∈ V at equiv
      rw [sub_add_cancel,sub_add_eq_add_sub,add_sub_assoc] at equiv
      exact equiv
    rw [hb,mul_comm,mul_smul,sub_nsmul x lt'.le,← sub_eq_add_neg]
    exact period_nsmul per b
  rcases lt_or_gt_of_ne ne with h|h
  · exact step h eq
  · exact step h eq.symm

end
end DMM.CM
