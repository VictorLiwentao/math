module

public import SolvedProblems.RenyiReferenceBalls

@[expose] public section
noncomputable section
namespace PowerTail
open MeasureTheory Real Set Metric

def PowerConcave {E : Type*} [AddCommMonoid E] [Module ℝ E] (s : ℝ) (u : E→ℝ) :=
  ConcaveOn ℝ (posSet u) (fun x=>(u x)^s)

theorem homothety_image_meas {n : ℕ} {A : Set (Space n)} (h : MeasurableSet A)
    (x : Space n) {t : ℝ} (ht : t≠0) : MeasurableSet (AffineMap.homothety x t '' A) := by
  let e:=AffineEquiv.homothetyUnitsMulHom x (Units.mk0 t ht)
  change MeasurableSet (e.toEquiv '' A)
  rw [e.image_eq_preimage_symm]
  exact h.preimage (AffineMap.homothety_continuous x t⁻¹).measurable

theorem homothety_mix {n : ℕ} (x y : Space n) (t : ℝ) :
    AffineMap.homothety x t y=t • y+(1-t) • x := by
  rw [AffineMap.homothety_apply];change t • (y-x)+x=_
  module

theorem support_ball {n : ℕ} {ν : Measure (Space n)} [IsProbabilityMeasure ν] {p d B : ℝ}
    (hp : 0<p) {u : Space n→ℝ} (H : Prescribed ν p d u)
    (outside : ν.real (closedBall 0 B)ᶜ<exp (-d)/2) :
    exp (-d)/2≤ν.real (posSet u ∩ closedBall 0 B) := by
  have mass:=support_mass hp H
  have decomp:=measureReal_inter_add_sdiff (μ:=ν) (s:=posSet u) (t:=closedBall 0 B) measurableSet_closedBall
  have le:=measureReal_mono (μ:=ν) (show posSet u \ closedBall 0 B ⊆ (closedBall 0 B)ᶜ from fun _ h=>h.2)
  linarith

theorem polynomial_growth {n : ℕ} {a b p d s : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b)
    (hp : 0<p) (hs : 0<s) : ∃C : ℝ,0<C ∧ ∀u : Space n→ℝ, Prescribed (reference n a b) p d u →
      PowerConcave s u → ∀x,u x≤C*(2+‖x‖)^(1/s) := by
  let ν:=reference n a b
  letI : IsProbabilityMeasure ν:=reference_probability n ha hb hk
  let δ:=exp (-d)/2
  have pd : 0<δ:=by dsimp [δ];positivity
  obtain ⟨B,bp,outside⟩:=small_complement ν pd
  let ρ:=profile a b (B+1)
  have pr : 0<ρ:=by unfold ρ profile;positivity
  let m:=ρ*(1/2:ℝ)^(n+1)*δ
  have pm : 0<m:=by dsimp [m];positivity
  refine ⟨m⁻¹,inv_pos.mpr pm,?_⟩
  intro u H F x
  by_cases hx:0<u x
  case neg=>exact (not_lt.mp hx).trans (by positivity)
  let A:=posSet u ∩ closedBall 0 B
  have ma : MeasurableSet A:=(measurableSet_lt measurable_const H.measurable).inter measurableSet_closedBall
  have ba (y) (hy:y∈A) : ‖y‖≤B:=by simpa using hy.2
  let w:=(2+‖x‖)⁻¹
  let t:=1-w
  have den : 0<2+‖x‖:=by positivity
  have pw : 0<w:=inv_pos.mpr den
  have half : w≤1/2:=by unfold w;rw [←one_div];gcongr <;> linarith [norm_nonneg x]
  have pt : 0<t:=by dsimp [t];linarith
  have half' : (1/2:ℝ)≤t:=by dsimp [t];linarith
  have tw : t+w=1:=by dsimp [t];ring
  let J:=AffineMap.homothety x t '' A
  have mj : MeasurableSet J:=homothety_image_meas ma x pt.ne'
  have bj (z) (hz:z∈J) : ‖z‖≤B+1 := by
    obtain ⟨y,hy,rfl⟩:=hz
    rw [homothety_mix,show 1-t=w by dsimp [t];ring]
    have b1:=mul_le_mul_of_nonneg_left (ba y hy) pt.le
    have b2 : w*‖x‖≤1 := by change (2+‖x‖)⁻¹*‖x‖≤1;rw [←div_eq_inv_mul,div_le_one den];linarith
    apply (norm_add_le ..).trans;rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pw,abs_of_pos pt]
    nlinarith [mul_nonneg pw.le bp.le]
  have volumeJ : volume.real J=t^(n+1)*volume.real A := by
    simp [J,Measure.real,Measure.addHaar_image_homothety,finrank_euclideanSpace_fin,ENNReal.toReal_mul,abs_of_nonneg (pow_nonneg pt.le _)] <;> exact Or.inl (pow_nonneg pt.le _)
  have massA : δ≤refFactor n a b*volume.real A :=
    (support_ball (ν:=ν) hp H outside).trans (measure_reference_bounds ha hb ma ba).2
  have massJ : m≤ν.real J := by
    apply le_trans _ (measure_reference_bounds ha hb mj bj).1
    rw [volumeJ];change ρ*(1/2:ℝ)^(n+1)*δ≤refFactor n a b*(ρ*(t^(n+1)*volume.real A))
    calc _≤ρ*t^(n+1)*(refFactor n a b*volume.real A) := by gcongr
         _=_ := by ring
  let v:=w^(1/s)*u x
  have pv : 0≤v:=mul_nonneg (Real.rpow_nonneg pw.le _) hx.le
  have low (z) (hz:z∈J) : v≤u z := by
    obtain ⟨y,hy,rfl⟩:=hz
    rw [homothety_mix,show 1-t=w by dsimp [t];ring]
    have h:=F.2 hy.1 hx pt.le pw.le tw
    simp only [smul_eq_mul] at h
    have e:=le_trans (le_add_of_nonneg_left (mul_nonneg pt.le (Real.rpow_nonneg (H.nonnegative y) s))) h
    have h':=Real.rpow_le_rpow (mul_nonneg pw.le (Real.rpow_nonneg hx.le _)) e (one_div_nonneg.mpr hs.le)
    simpa [v,Real.mul_rpow pw.le (Real.rpow_nonneg hx.le s),←Real.rpow_mul hx.le,←Real.rpow_mul (H.nonnegative _) ,hs.ne'] using h'
  have normed : ν.real J*v≤1 := by
    rw [←H.normalized]
    apply le_trans _ (setIntegral_le_integral (s:=J) H.integrable (Filter.Eventually.of_forall H.nonnegative))
    simpa using setIntegral_mono_on (integrableOn_const (measure_ne_top ν J)) H.integrable.integrableOn mj low
  have product: m*v≤1:=(mul_le_mul_of_nonneg_right massJ pv).trans normed
  have uw : v≤m⁻¹ := by rw [←one_div,le_div_iff₀ pm,mul_comm];exact product
  have eq : v*(2+‖x‖)^(1/s)=u x := by
    dsimp [v,w];rw [Real.inv_rpow den.le];field_simp
  rw [←eq];exact mul_le_mul_of_nonneg_right uw (Real.rpow_nonneg den.le _)

end PowerTail
