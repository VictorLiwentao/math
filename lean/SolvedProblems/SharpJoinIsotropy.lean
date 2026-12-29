module

public import SolvedProblems.SharpJoinMoments

/-! Sign symmetry and unit-volume scaling of the cubical join. -/

@[expose] public section
noncomputable section
namespace IsotropicRadius.Join
open MeasureTheory Real Set Cubical Power RadiusSections
open scoped Pointwise RealInnerProductSpace
variable {d m : ℕ} {p q L : ℝ}

theorem reflection (d m : ℕ) (q p : ℝ) (g : Space d × Space m → ℝ) :
    (∫ z in body d m q p,g (z.1,-z.2)) = ∫ z in body d m q p,g z := by
  have h : MeasurePreserving (Prod.map (id : Space d → Space d) (Neg.neg : Space m → Space m))
      volume volume := (MeasurePreserving.id _).prod (Measure.measurePreserving_neg _)
  have he : MeasurableEmbedding (Neg.neg : Space m → Space m) :=
    (MeasurableEquiv.neg _).measurableEmbedding
  have hs : Prod.map (id : Space d → Space d) (Neg.neg : Space m → Space m) ⁻¹' body d m q p =
      body d m q p := by
    ext x
    simp [body,gauge]
  have E := h.setIntegral_preimage_emb (MeasurableEmbedding.id.prodMap he) g (body d m q p)
  rw [hs] at E
  exact E

theorem joint_square (hd : 0<d) (hm : 0<m) (hq : 0<q) (hp : 0<p)
    (v : Space d) (w : Space m) :
    (∫ z in body d m q p,(direction v z.1.ofLp + direction w z.2.ofLp)^2) =
      volume.real (body d m q p) * ((q*a d m)^2 * ‖v‖^2 + (p*a m d)^2 * ‖w‖^2) := by
  let A (z : Space d × Space m) := direction v z.1.ofLp
  let B (z : Space d × Space m) := direction w z.2.ofLp
  let K := body d m q p
  have ck := compact_body d m hq hp
  have ca : Continuous A := by unfold A direction; fun_prop
  have cb : Continuous B := by unfold B direction; fun_prop
  have I (g : Space d × Space m → ℝ) (cg : Continuous g) : IntegrableOn g K :=
    cg.continuousOn.integrableOn_compact ck
  have Neg (z : Space d × Space m) : B (z.1,-z.2) = - B z := by
    simp [B,direction,Finset.sum_neg_distrib]
  have E : (∫ z in K,(A z-B z)^2) = ∫ z in K,(A z+B z)^2 := by
    have H := reflection d m q p (fun z => (A z + B z)^2)
    have e (z : Space d × Space m) : A (z.1,-z.2) = A z := rfl
    simp_rw [Neg,e,← sub_eq_add_neg] at H
    exact H
  have Q : (∫ z in K,(A z+B z)^2) + (∫ z in K,(A z-B z)^2) =
      2*((∫ z in K, A z^2)+(∫ z in K,B z^2)) := by
    rw [← integral_add (I (fun z => (A z+B z)^2) ((ca.add cb).pow 2)) (I (fun z => (A z-B z)^2) ((ca.sub cb).pow 2)),
      ← integral_add (I (fun z => A z^2) (ca.pow 2)) (I (fun z => B z^2) (cb.pow 2)),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [E] at Q
  unfold K A B at Q
  rw [first_square hm hq hp,second_square hd hq hp] at Q
  linarith only [Q]

theorem isotropy (hd : 0<d) (hm : 0<m) (hl : 0<L)
    (vol : volume.real (body d m (L/a d m) (L/a m d))=1) :
    BodyIsotropy (body d m (L/a d m) (L/a m d)) L := by
  intro v w
  have X := (a_mem d hm).1
  have Y := (a_mem m hd).1
  have H := joint_square hd hm (div_pos hl X) (div_pos hl Y) v w
  rw [vol,one_mul,div_mul_cancel₀ _ X.ne',div_mul_cancel₀ _ Y.ne',← mul_add] at H
  exact H

end IsotropicRadius.Join
