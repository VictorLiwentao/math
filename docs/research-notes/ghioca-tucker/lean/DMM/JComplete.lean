import DMM.JApplyCharts
import DMM.JApplyMinors3
import DMM.JApplyMinors4
import DMM.JacobianOpen

/-! The two characteristic-101 unit certificates rule out any projective
rank defect at parameter zero. Homogeneous specialization transports
this assertion to characteristic zero. The pencil argument then gives
a common principal open on which the map has no base point and both
intersections have independent gradients. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
universe u

theorem JQ_101 (K : Type*) [Field K] (hp : (101:K) = 0) : NoPoint (J Q) K :=
  noPoint_of_four_charts JQ_hom
    (fun x y z => normal_chart4 hp x y z (jn4d01 x y z) (jn4d02 x y z)
      (jn4d03 x y z) (jn4d13 x y z))
    (fun x y => normal_chart3 hp x y (jn3d01 x y))
    (normal_chart2 hp) (normal_chart1 hp)

theorem JFz_101 (K : Type*) [Field K] (hp : (101:K) = 0) : NoPoint (J Fz) K :=
  noPoint_of_four_charts JFz_hom
    (fun x y z => curve_chart4 hp x y z (jc4d01 x y z) (jc4d02 x y z)
      (jc4d03 x y z) (jc4d12 x y z))
    (fun x y => curve_chart3 hp x y (jc3d01 x y))
    (curve_chart2 hp) (curve_chart1 hp)

theorem JQ_charZero (K : Type*) [Field K] [CharZero K] : NoPoint (J Q) K :=
  lift (J Q) JQ_hom (fun L _ => JQ_101 L) K

theorem JFz_charZero (K : Type*) [Field K] [CharZero K] : NoPoint (J Fz) K :=
  lift (J Fz) JFz_hom (fun L _ => JFz_101 L) K

theorem principal_open_certified :
    ∃ P : Polynomial ℚ, P.eval 0 ≠ 0 ∧ ∀ (K : Type u) [Field K] [CharZero K],
      ∀ t : K, Polynomial.aeval t P ≠ 0 →
        BaseFree t ∧ GoodJacobian Q t ∧ GoodJacobian Fz t :=
  principal_open (JQ_charZero ℂ) (JFz_charZero ℂ)

theorem principal_rank_open :
    ∃ P : Polynomial ℚ, P.eval 0 ≠ 0 ∧ ∀ (K : Type u) [Field K] [CharZero K],
      ∀ t : K, Polynomial.aeval t P ≠ 0 →
        BaseFree t ∧
        (∀ x : Fin 4 → K, x ≠ 0 → q (point x) = 0 → B t (point x) = 0 →
          RankTwo x (q (indets K)) (B (C t) (indets K))) ∧
        (∀ x : Fin 4 → K, x ≠ 0 → onCurve t (point x) →
          RankTwo x (fz (indets K)) (B (C t) (indets K))) := by
  obtain ⟨P,hP,h⟩ := principal_open_certified.{u}
  refine ⟨P,hP,?_⟩
  intro K _ _ t ht
  obtain ⟨hb,hq,hf⟩ := h K t ht
  exact ⟨hb,(goodJacobian_Q_iff t).mp hq,(goodJacobian_Fz_iff t).mp hf⟩

theorem rank_generic {K : Type u} [Field K] [CharZero K] {t : K}
    (ht : Transcendental ℚ t) :
    BaseFree t ∧
    (∀ x : Fin 4 → K, x ≠ 0 → q (point x) = 0 → B t (point x) = 0 →
      RankTwo x (q (indets K)) (B (C t) (indets K))) ∧
    (∀ x : Fin 4 → K, x ≠ 0 → onCurve t (point x) →
      RankTwo x (fz (indets K)) (B (C t) (indets K))) := by
  obtain ⟨P,hP,h⟩ := principal_rank_open.{u}
  exact h K t (fun he => ht ⟨P,fun hz => hP (by rw [hz,Polynomial.eval_zero]),he⟩)

end DMM.Specialize
