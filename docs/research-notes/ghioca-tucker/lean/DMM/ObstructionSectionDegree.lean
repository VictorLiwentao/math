import DMM.ObstructionSection
import DMM.ObstructionReduction

/-! A degree comparison from a common hyperplane on two horizontal
sections. Neither integration nor information about regular points of
the common image is used. -/
namespace DMM.CM
open Set Function
noncomputable section

def inPlane (c : Fin 4 → ℂ) (p : P3 ℂ) : Prop := planeValue c p.rep = 0

lemma inPlane_lift (c : Fin 4 → ℂ) {p : P3 ℂ} {x : Fin 4 → ℂ} (hx : x ≠ 0)
    (e : Projectivization.mk ℂ x hx = p) : planeValue c x = 0 ↔ inPlane c p := by
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ hx p.rep_nonzero).mp
    (e.trans p.mk_rep.symm)
  have hn : a ≠ 0 := by intro h; apply hx; rw [← ha,h,zero_smul]
  have hm : planeValue c x = a * planeValue c p.rep := by
    rw [← ha]
    simp only [planeValue,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm a]
  rw [hm,mul_eq_zero]
  exact or_iff_right hn

variable {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {l a b : ℕ}

lemma on_section (G : ProjectiveLift g) (c : Fin 4 → ℂ) (P Q : EP ℂ) :
    P ∈ planeSection G Q c ↔ inPlane c (g (eta (P,Q))) :=
  inPlane_lift c (G.free _ (seg_ne P Q)) (G.lift _ _)

lemma section_size (G : ProjectiveLift g) (c : Fin 4 → ℂ)
    (w : ScalarCover αCM βCM) :
    {P : EP ℂ | inPlane c (g (eta (coverMap w (P,0))))}.ncard =
      (planeSection G w.shift.2 c).ncard * linDegree w := by
  let S := planeSection G w.shift.2 c
  let T := (fun P => P + w.shift.1) ⁻¹' S
  have count : T.ncard = S.ncard := by
    refine ncard_congr (fun x _ => x+w.shift.1) (fun _ h => h)
      (fun _ _ _ _ h => add_right_cancel h) ?_
    intro y hy
    exact ⟨y-w.shift.1,show y-w.shift.1+w.shift.1 ∈ S by rwa [sub_add_cancel],
      sub_add_cancel _ _⟩
  have e : {P : EP ℂ | inPlane c (g (eta (coverMap w (P,0))))} = w.lin ⁻¹' T := by
    ext x
    change inPlane c (g (eta (w.lin x + w.shift.1,w.lin 0+w.shift.2))) ↔
      w.lin x+w.shift.1 ∈ planeSection G w.shift.2 c
    rw [map_zero,zero_add,on_section]
  rw [e,pull_ncard _ w.onto,count]
  rfl

theorem matched_unequal (hl : 1 < l) (hG : PresentedByForms G l) (lt : a < b)
    (u v : ScalarCover αCM βCM) (fin : {x | u.lin x = 0}.Finite)
    (matchUV : ∀ x : Toroid, (coverMap u x,coverMap v x) ∈ incidence g a b) :
    linDegree u ≠ linDegree v := by
  obtain ⟨c,hc,hc'⟩ := compare_sections (forms_iter hG a) (forms_iter hG b)
    (pow_pos (Nat.zero_lt_of_lt hl) b) u.shift.2 v.shift.2
  have eq : {P : EP ℂ | inPlane c (g^[a] (eta (coverMap u (P,0))))} =
      {P : EP ℂ | inPlane c (g^[b] (eta (coverMap v (P,0))))} := by
    ext x
    have h : g^[a] (eta (coverMap u (x,0))) = g^[b] (eta (coverMap v (x,0))) :=
      matchUV (x,0)
    exact iff_of_eq (congrArg (inPlane c) h)
  have card := congrArg Set.ncard eq
  rw [section_size (iterLift G a),section_size (iterLift G b),hc'] at card
  intro e
  rw [← e] at card
  have pos : 0 < linDegree u := (ncard_pos fin).mpr ⟨0,map_zero _⟩
  have d := Nat.eq_of_mul_eq_mul_right pos card
  rw [d] at hc
  exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hl lt) (by decide : 0 < 2)).not_ge hc
end
end DMM.CM
