module

public import SolvedProblems.SharpRadiusSections

/-! The power profile of a convex body's section volumes. -/

@[expose] public section
noncomputable section
namespace RadiusSections
open IsotropicRadius MeasureTheory Real Set
open scoped RealInnerProductSpace Pointwise

theorem section_rescale {m : ℕ} {r : ℝ} (hr : 0 < r) (S : Set (Space m)) (z : ℝ) :
    z * r^m ≤ volume.real S ↔ z ≤ volume.real (r⁻¹ • S) := by
  rw [Measure.real,Measure.real,Measure.addHaar_smul_of_nonneg volume (inv_pos.mpr hr).le,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    inv_pow,mul_comm _ (volume S).toReal,← div_eq_mul_inv,le_div_iff₀ (pow_pos hr m)]

/-- Normalize each fiber by its proposed radius before applying the logarithmic
Brunn–Minkowski inequality. This argument also allows vanishing central volume. -/
theorem power_combination {n m : ℕ} {K : Set (Space (n+1) × Space m)}
    (ck : IsCompact K) (cv : Convex ℝ K) {L : ℝ} (hL : 0 < L) (hm : 0 < m)
    {x y : Space (n+1)} {r s a b : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : normalizedSection K L 0 * r^m ≤ normalizedSection K L x)
    (hy : normalizedSection K L 0 * s^m ≤ normalizedSection K L y) :
    normalizedSection K L 0 * (a*r+b*s)^m ≤ normalizedSection K L (a • x + b • y) := by
  have _hm := hm
  rcases ha.eq_or_lt with ea|ha
  · subst a
    rw [zero_add] at hab
    simpa [hab] using hy
  rcases hb.eq_or_lt with eb|hb
  · subst b
    rw [add_zero] at hab
    simpa [hab] using hx
  let w := a*r+b*s
  have hw : 0<w := by unfold w; positivity
  let u := a*r/w
  let v := b*s/w
  have hu : 0<u := by unfold u; positivity
  have hv : 0<v := by unfold v; positivity
  have hsum : u+v=1 := by rw [show u+v=w/w by unfold u v w; ring,div_self hw.ne']
  have H := euclidean_bm
    (IsCompact.smul r⁻¹ (vertical_compact ck (L • x)))
    (IsCompact.smul s⁻¹ (vertical_compact ck (L • y)))
    (IsCompact.smul w⁻¹ (vertical_compact ck (L • (a • x+b • y))))
    ((vertical_convex cv _).smul _) ((vertical_convex cv _).smul _)
    ((vertical_convex cv _).smul _) hu hv hsum (by
      rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
      refine ⟨a • p+b • q,?_,?_⟩
      · have m' := cv (x:=(L • x,p)) hp (y:=(L • y,q)) hq ha.le hb.le hab
        change (a • (L • x)+b • (L • y),a • p+b • q)∈K at m'
        change (L • (a • x+b • y),a • p+b • q)∈K
        simpa only [smul_add,smul_comm L a,smul_comm L b] using m'
      · have U : w⁻¹*a = u*r⁻¹ := by unfold u; field_simp
        have V : w⁻¹*b = v*s⁻¹ := by unfold v; field_simp
        dsimp only
        rw [smul_add,smul_smul,smul_smul,smul_smul,smul_smul,U,V])
  let z := sectionVolume K (L • (0 : Space (n+1)))
  have hz : 0≤z := ENNReal.toReal_nonneg
  have norm (p : Space (n+1)) {t : ℝ} (ht : 0<t) :
      normalizedSection K L 0 * t^m ≤ normalizedSection K L p ↔
      z ≤ volume.real (t⁻¹ • vertical K (L • p)) := by
    rw [← section_rescale ht,normalizedSection,normalizedSection,mul_assoc,
      mul_le_mul_iff_right₀ (pow_pos hL _)]
    rfl
  rw [norm _ hw]
  have X := Real.rpow_le_rpow hz ((norm _ hr).mp hx) hu.le
  have Y := Real.rpow_le_rpow hz ((norm _ hs).mp hy) hv.le
  have T := mul_le_mul X Y (Real.rpow_nonneg hz _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [← Real.rpow_add_of_nonneg hz hu.le hv.le,hsum,Real.rpow_one] at T
  exact T.trans H

end RadiusSections
