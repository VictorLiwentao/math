module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
namespace DupinSquare
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
abbrev E := ℝ × ℝ

def bump : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def density (z : E) := bump.normed volume z.1 * bump.normed volume z.2
def base : Measure E := volume.withDensity (fun z => ENNReal.ofReal (density z))

theorem smooth_density : ContDiff ℝ ∞ density :=
  (bump.contDiff_normed.comp contDiff_fst).mul (bump.contDiff_normed.comp contDiff_snd)

theorem density_nonneg (z : E) : 0≤density z :=
  mul_nonneg (bump.nonneg_normed _) (bump.nonneg_normed _)

theorem density_neg (z : E) : density (-z) = density z := by
  simp [density,bump.normed_neg]

theorem one_support (x : ℝ) : bump.normed volume x ≠ 0 ↔ |x| < 1 := by
  change x ∈ Function.support (bump.normed volume) ↔ _
  rw [bump.support_normed_eq]
  simp [Metric.mem_ball,Real.dist_eq,bump]

theorem density_support (z : E) : density z ≠ 0 ↔ |z.1|<1 ∧ |z.2|<1 := by
  simp [density,mul_ne_zero_iff,one_support]

theorem density_compact : HasCompactSupport density := by
  apply HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc (α:=ℝ) (a:=-1) (b:=1)).prod (isCompact_Icc (a:=-1) (b:=1)))
  intro z hz
  obtain ⟨h₁,h₂⟩ := (density_support z).mp hz
  exact ⟨abs_le.mp h₁.le,abs_le.mp h₂.le⟩

theorem probability : IsProbabilityMeasure base := by
  constructor
  simp only [base,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [←ofReal_integral_eq_lintegral_ofReal (smooth_density.continuous.integrable_of_hasCompactSupport density_compact)
      (Eventually.of_forall density_nonneg)]
  change ENNReal.ofReal (∫ z, bump.normed volume z.1 * bump.normed volume z.2
      ∂(volume : Measure ℝ).prod volume) = 1
  rw [integral_prod_mul,bump.integral_normed]; simp

attribute [instance] probability

def value (a b : ℝ) (z : E) := a*z.1+b*z.2
def cap (a b c : ℝ) : Set E := {z | c≤value a b z}
def tail (a b c : ℝ) := base.real (cap a b c)

theorem continuous_value (a b : ℝ) : Continuous (value a b) :=
  (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

theorem measurable_cap (a b c : ℝ) : MeasurableSet (cap a b c) :=
  (isClosed_le continuous_const (continuous_value a b)).measurableSet

def level (a b c : ℝ) : AffineSubspace ℝ E where
  carrier := {z | value a b z=c}
  smul_vsub_vadd_mem' u x y z hx hy hz := by
    change a*(u*(x.1-y.1)+z.1)+b*(u*(x.2-y.2)+z.2)=c
    change a*x.1+b*x.2=c at hx
    change a*y.1+b*y.2=c at hy
    change a*z.1+b*z.2=c at hz
    linear_combination u*hx-u*hy+hz

theorem level_proper {a b : ℝ} (h : a≠0 ∨ b≠0) (c : ℝ) : level a b c ≠ ⊤ := by
  intro he
  have all (z : E) : value a b z = c := show z∈level a b c from he ▸ AffineSubspace.mem_top ..
  have z := all (0,0)
  have x := all (1,0)
  have y := all (0,1)
  simp [value] at x y z
  rcases h with h|h <;> apply h <;> linarith

local instance volumeHaar : (volume : Measure E).IsAddHaarMeasure :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume))

theorem level_null {a b : ℝ} (h : a≠0 ∨ b≠0) (c : ℝ) :
    base {z | value a b z=c}=0 :=
  withDensity_absolutelyContinuous _ _ (Measure.addHaar_affineSubspace volume (level a b c) (level_proper h c))

theorem neg_preimage (s : Set E) (hs : MeasurableSet s) : base ((-·) ⁻¹' s) = base s := by
  simp only [base,withDensity_apply _ hs,withDensity_apply _ (measurable_neg hs)]
  have mp : MeasurePreserving (fun z : E => -z) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  have h := mp.setLIntegral_comp_preimage hs
    (ENNReal.measurable_ofReal.comp smooth_density.continuous.measurable)
  simpa only [Function.comp_apply,density_neg] using h

theorem tail_pair {a b : ℝ} (nz : a≠0 ∨ b≠0) (c : ℝ) :
    tail a b c + tail a b (-c) = 1 := by
  have neg := neg_preimage (cap a b (-c)) (measurable_cap ..)
  have union_eq : (-·) ⁻¹' cap a b (-c) = {z | value a b z≤c} := by
    ext z; change -c ≤ a*(-z.1)+b*(-z.2) ↔ a*z.1+b*z.2≤c
    constructor <;> intro h <;> linarith
  rw [union_eq] at neg
  have simpNull : {z | value a b z≤c} =ᵐ[base] (cap a b c)ᶜ := by
    have ae : ∀ᵐ z ∂base, value a b z ≠ c := by simpa only [ae_iff,ne_eq,not_not] using level_null nz c
    filter_upwards [ae] with z hz
    apply propext
    change value a b z≤c ↔ ¬ c≤value a b z
    exact ⟨fun h => (lt_of_le_of_ne h hz).not_ge,fun h => (lt_of_not_ge h).le⟩
  unfold tail
  rw [←show base.real {z | value a b z≤c}=base.real (cap a b (-c)) from congrArg ENNReal.toReal neg,
    measureReal_congr simpNull,probReal_compl_eq_one_sub (measurable_cap ..)]
  ring

theorem bound_value {a b : ℝ} (nz : a≠0 ∨ b≠0) {z : E} (hz : density z≠0) :
    value a b z < |a|+|b| := by
  obtain ⟨x,y⟩ := (density_support z).mp hz
  have aux (v w : ℝ) (h : |w|<1) : v*w ≤ |v| := by
    have := mul_le_mul_of_nonneg_left h.le (abs_nonneg v)
    simpa [abs_mul] using (le_abs_self (v*w)).trans (by simpa [abs_mul] using this)
  have strict (v w : ℝ) (h : |w|<1) (ne : v≠0) : v*w < |v| := by
    exact (le_abs_self (v*w)).trans_lt (by simpa [abs_mul] using (mul_lt_mul_of_pos_left h (abs_pos.mpr ne)))
  rcases nz with h|h
  · exact add_lt_add_of_lt_of_le (strict _ _ x h) (aux _ _ y)
  · exact add_lt_add_of_le_of_lt (aux _ _ x) (strict _ _ y h)

theorem tail_zero {a b : ℝ} (nz : a≠0 ∨ b≠0) {c : ℝ} (hc : |a|+|b|≤c) :
    tail a b c=0 := by
  suffices h : base (cap a b c)=0 by simp [tail,measureReal_def,h]
  apply (withDensity_apply_eq_zero (ENNReal.measurable_ofReal.comp smooth_density.continuous.measurable)).mpr
  apply measure_mono_null (t:=∅) _ (measure_empty)
  rintro z ⟨mem,capm⟩
  have nonz : density z≠0 := by intro h; exact mem (by simp [h])
  exact (bound_value nz nonz).not_ge (hc.trans capm)

end DupinSquare
end

section
namespace DupinSquare
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

theorem tail_lt_of_point {a b c : ℝ} {z : E}
    (x : |z.1|<1) (y : |z.2|<1) (below : value a b z<c) : tail a b c < 1 := by
  let U := {w : E | |w.1|<1 ∧ |w.2|<1 ∧ value a b w<c}
  have op : IsOpen U := (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_snd.abs continuous_const).inter (isOpen_lt (continuous_value a b) continuous_const))
  have positive : volume U ≠ 0 := (op.measure_pos volume ⟨z,x,y,below⟩).ne'
  have poss : base (cap a b c)ᶜ ≠ 0 := by
    intro h
    have zero := (withDensity_apply_eq_zero (μ:=volume)
        (ENNReal.measurable_ofReal.comp smooth_density.continuous.measurable)).mp h
    apply positive
    apply measure_mono_null _ zero
    intro w hw
    refine ⟨?_,not_le.mpr hw.2.2⟩
    exact (ENNReal.ofReal_pos.mpr ((density_nonneg w).lt_of_ne
      (Ne.symm ((density_support w).mpr ⟨hw.1,hw.2.1⟩)))).ne'
  have realpos : 0<base.real (cap a b c)ᶜ := ENNReal.toReal_pos poss (measure_ne_top base _)
  rw [probReal_compl_eq_one_sub (measurable_cap ..)] at realpos
  change base.real _ < 1
  linarith

def patch (h : E) := base.map (fun w => w+h)
def patchDensity (h w : E) := density (w-h)

instance patch_probability (h : E) : IsProbabilityMeasure (patch h) := by
  constructor
  simp [patch,Measure.map_apply (show Measurable (fun w : E => w+h) by fun_prop)]

theorem patch_smooth (h : E) : ContDiff ℝ ∞ (patchDensity h) :=
  smooth_density.comp (contDiff_id.sub contDiff_const)

theorem patch_compact (h : E) : HasCompactSupport (patchDensity h) := by
  exact density_compact.comp_homeomorph (Homeomorph.addRight (-h))

theorem patch_law (h : E) :
    patch h = volume.withDensity (fun z => ENNReal.ofReal (patchDensity h z)) := by
  ext1 s hs
  rw [patch,Measure.map_apply (show Measurable (fun w : E => w+h) by fun_prop) hs,
    base,withDensity_apply _ ((show Measurable (fun w : E => w+h) by fun_prop) hs),withDensity_apply _ hs]
  have mp : MeasurePreserving (fun w : E => w+h) volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) h.1).prod (measurePreserving_add_right (volume : Measure ℝ) h.2)
  have H := mp.setLIntegral_comp_preimage hs (ENNReal.measurable_ofReal.comp (patch_smooth h).continuous.measurable)
  simpa only [Function.comp_apply,patchDensity,add_sub_cancel_right] using H

theorem patch_cap (h : E) (a b c : ℝ) :
    (patch h).real (cap a b c) = tail a b (c-value a b h) := by
  unfold Measure.real patch tail
  rw [Measure.map_apply (show Measurable (fun w : E => w+h) by fun_prop) (measurable_cap ..)]
  congr 2
  ext w
  change c ≤ a*(w.1+h.1)+b*(w.2+h.2) ↔ c-(a*h.1+b*h.2)≤a*w.1+b*w.2
  constructor <;> intro h <;> linarith

def mix : Measure E := (4:ℝ≥0∞)⁻¹ •
  (patch (2,0) + patch (-2,0) + patch (0,2) + patch (0,-2))

instance mix_probability : IsProbabilityMeasure mix := by
  constructor
  simp [mix,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [show (4:ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4⁻¹ * 4 by ring, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

def mixDensity (w : E) := (1/4:ℝ) *
  (patchDensity (2,0) w + patchDensity (-2,0) w + patchDensity (0,2) w + patchDensity (0,-2) w)

theorem mix_smooth : ContDiff ℝ ∞ mixDensity :=
  contDiff_const.mul ((((patch_smooth _).add (patch_smooth _)).add (patch_smooth _)).add (patch_smooth _))

theorem mix_compact : HasCompactSupport mixDensity :=
  ((((patch_compact _).add (patch_compact _)).add (patch_compact _)).add (patch_compact _)).mul_left

theorem mix_nonneg (z : E) : 0 ≤ mixDensity z := by
  unfold mixDensity patchDensity
  exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (density_nonneg _) (density_nonneg _)) (density_nonneg _)) (density_nonneg _))

theorem mix_law : mix = volume.withDensity (fun z => ENNReal.ofReal (mixDensity z)) := by
  let f (h : E) (z : E) := ENNReal.ofReal (patchDensity h z)
  have fm (h : E) : Measurable (f h) := ENNReal.measurable_ofReal.comp (patch_smooth h).continuous.measurable
  have id : (fun z => ENNReal.ofReal (mixDensity z)) = (4:ℝ≥0∞)⁻¹ •
      (f (2,0) + f (-2,0) + f (0,2) + f (0,-2)) := by
    funext z
    have nn (h : E) : 0 ≤ patchDensity h z := density_nonneg _
    simp only [mixDensity,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4),ENNReal.ofReal_add
      (add_nonneg (add_nonneg (nn _) (nn _)) (nn _)) (nn _), ENNReal.ofReal_add
      (add_nonneg (nn _) (nn _)) (nn _), ENNReal.ofReal_add (nn _) (nn _),Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,f]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [id,withDensity_smul _ ((((fm _).add (fm _)).add (fm _)).add (fm _)),
    withDensity_add_left (((fm _).add (fm _)).add (fm _)),withDensity_add_left ((fm _).add (fm _)),
    withDensity_add_left (fm _)]
  simp only [mix,patch_law,f]

theorem paired (g : ℝ → ℝ) (a c : ℝ) :
    g (c-2*a) + g (c+2*a) = g (c-2*|a|)+g (c+2*|a|) := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; simp [sub_eq_add_neg,add_comm]

theorem cap_formula (a b c : ℝ) :
    mix.real (cap a b c) = (tail a b (c-2*|a|) + tail a b (c+2*|a|) +
      (tail a b (c-2*|b|) + tail a b (c+2*|b|)))/4 := by
  rw [mix,measureReal_ennreal_smul_apply, measureReal_add_apply (by finiteness) (by finiteness), measureReal_add_apply (by finiteness) (by finiteness), measureReal_add_apply (by finiteness) (by finiteness)]
  simp only [patch_cap]
  simp only [value,mul_zero,zero_add,add_zero,mul_neg,sub_neg_eq_add]
  rw [←paired (tail a b) a c,←paired (tail a b) b c]
  simp [mul_comm]; ring

theorem supporting_mass {a b : ℝ} (nz : a≠0 ∨ b≠0) :
    mix.real (cap a b (|a|+|b|)) = 1/4 := by
  rw [cap_formula]
  rw [tail_zero nz (by linarith [abs_nonneg a] : |a|+|b|≤|a|+|b|+2*|a|),
    tail_zero nz (by linarith [abs_nonneg b] : |a|+|b|≤|a|+|b|+2*|b|)]
  have pair := tail_pair nz (|b|-|a|)
  rw [show |a|+|b|-2*|a|= |b|-|a| by ring, show |a|+|b|-2*|b| = -(|b|-|a|) by ring]
  linarith

end DupinSquare
end

section
namespace DupinSquare
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

def square : Set E := {z | |z.1|≤1 ∧ |z.2|≤1}

/-- Every closed outer halfplane whose boundary passes through z must contain
at least one quarter of the law. This is the quarter-depth region. -/
def Region (μ : Measure E) : Set E :=
  {z | ∀ a b : ℝ, a≠0 ∨ b≠0 → 1/4 ≤ μ.real (cap a b (value a b z))}

theorem coordinate_bound (a x : ℝ) (hx : |x|≤1) : a*x ≤ |a| :=
  (le_abs_self _).trans (by simpa [abs_mul] using (mul_le_mul_of_nonneg_left hx (abs_nonneg a)))

theorem support_bound {w : E} (hw : w∈square) (a b : ℝ) : value a b w≤ |a|+|b| :=
  add_le_add (coordinate_bound _ _ hw.1) (coordinate_bound _ _ hw.2)

def corner (a b : ℝ) : E := (if 0≤a then 1 else -1,if 0≤b then 1 else -1)

theorem corner_attains (a b : ℝ) : corner a b ∈ square ∧ value a b (corner a b)=|a|+|b| := by
  have sign (x : ℝ) : x*(if 0≤x then 1 else -1)=|x| := by
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  constructor
  · change |ite _ _ _|≤1 ∧ |ite _ _ _|≤1
    split_ifs <;> norm_num
  · exact congrArg₂ (·+·) (sign a) (sign b)

theorem axis_small {a b c : ℝ} (axis : (|a|=1 ∧ b=0) ∨ (a=0 ∧ |b|=1))
    (hc : 1<c) : mix.real (cap a b c)<1/4 := by
  have nz : a≠0 ∨ b≠0 := by
    rcases axis with ⟨h,_⟩|⟨_,h⟩
    · left; intro e; simp [e] at h
    · right; intro e; simp [e] at h
  have total : |a|+|b|=1 := by rcases axis with ⟨h,rfl⟩|⟨rfl,h⟩ <;> simp [h]
  have unit : a^2+b^2=1 := by
    rcases axis with ⟨h,rfl⟩|⟨rfl,h⟩
    · simpa [←sq_abs a,h]
    · simpa [←sq_abs b,h]
  have H (v : ℝ) : tail a b (c+2*|v|)=0 := tail_zero nz (by rw [total]; linarith [abs_nonneg v])
  have Z : tail a b c=0 := tail_zero nz (by rw [total]; exact hc.le)
  let s := min ((c-1)/2) (1/2)
  have sp : 0<s := lt_min (by linarith) (by norm_num)
  have ss : s≤1/2 := min_le_right ..
  have sc : s≤(c-1)/2 := min_le_left ..
  have ab : |-1+s|<1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have xy (v : ℝ) (h : |v|≤1) : |v*(-1+s)|<1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_lt (by simpa using ab)
  have witness : tail a b (c-2)<1 := by
    apply tail_lt_of_point (z:=(a*(-1+s),b*(-1+s)))
    · exact xy _ (by linarith [abs_nonneg b])
    · exact xy _ (by linarith [abs_nonneg a])
    · change a*(a*(-1+s))+b*(b*(-1+s))<c-2
      calc
        _ = (a^2+b^2)*(-1+s) := by ring
        _ < _ := by rw [unit]; linarith
  rw [cap_formula,H,H]
  rcases axis with ⟨ha,rfl⟩|⟨rfl,hb⟩
  · simpa [ha,Z] using (show (tail a 0 (c-2))/4<1/4 by linarith)
  · simpa [hb,Z] using (show (tail 0 b (c-2))/4<1/4 by linarith)

theorem region_square : Region mix = square := by
  ext w
  constructor
  · intro h
    constructor
    · apply abs_le.mpr
      constructor
      · by_contra! bad
        have low := h (-1) 0 (Or.inl (by norm_num))
        have high := axis_small (a:=-1) (b:=0) (c:=-w.1) (Or.inl ⟨by norm_num,rfl⟩) (by linarith)
        simp [value] at low
        linarith
      · by_contra! bad
        have low := h 1 0 (Or.inl one_ne_zero)
        have high := axis_small (a:=1) (b:=0) (c:=w.1) (Or.inl ⟨by norm_num,rfl⟩) bad
        simp [value] at low
        linarith
    · apply abs_le.mpr
      constructor
      · by_contra! bad
        have low := h 0 (-1) (Or.inr (by norm_num))
        have high := axis_small (a:=0) (b:=-1) (c:=-w.2) (Or.inr ⟨rfl,by norm_num⟩) (by linarith)
        simp [value] at low
        linarith
      · by_contra! bad
        have low := h 0 1 (Or.inr one_ne_zero)
        have high := axis_small (a:=0) (b:=1) (c:=w.2) (Or.inr ⟨rfl,by norm_num⟩) bad
        simp [value] at low
        linarith
  · intro hw a b nz
    rw [←supporting_mass nz]
    exact measureReal_mono (fun x hx => (support_bound hw a b).trans hx)

def Supporting (K : Set E) (a b c : ℝ) :=
  (a≠0 ∨ b≠0) ∧ (∀ z∈K, value a b z≤c) ∧ ∃ z∈K, value a b z=c

theorem dupin_square {a b c : ℝ} (h : Supporting square a b c) : mix.real (cap a b c)=1/4 := by
  obtain ⟨nz,le,⟨z,hz,eq⟩⟩ := h
  obtain ⟨mem,v⟩ := corner_attains a b
  have hi := le _ mem
  rw [v] at hi
  have lo := support_bound hz a b
  rw [eq] at lo
  rw [lo.antisymm hi,supporting_mass nz]

end DupinSquare
end

section
namespace DupinSquare
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

abbrev Transform := E ≃L[ℝ] E
def shift (A : Transform) (h : E) (z : E) := A z+h
def transformLaw (A : Transform) (h : E) (μ : Measure E) := μ.map (shift A h)

theorem shift_cont (A : Transform) (h : E) : Continuous (shift A h) :=
  A.continuous.add continuous_const

def axis₁ : E := (1,0)
def axis₂ : E := (0,1)

theorem linear_value (A : Transform) (a b : ℝ) (z : E) :
    value a b (A z) = value (value a b (A axis₁)) (value a b (A axis₂)) z := by
  have decomp : z=z.1 • axis₁ + z.2 • axis₂ := by ext <;> simp [axis₁,axis₂]
  conv_lhs => rw [decomp,map_add,map_smul,map_smul]
  change a*(z.1*(A axis₁).1+z.2*(A axis₂).1)+b*(z.1*(A axis₁).2+z.2*(A axis₂).2)=_
  unfold value; ring

theorem shift_value (A : Transform) (h : E) (a b : ℝ) (z : E) :
    value a b (shift A h z) = value (value a b (A axis₁)) (value a b (A axis₂)) z + value a b h := by
  rw [← linear_value]; unfold value shift
  change a*((A z).1+h.1)+b*((A z).2+h.2)=_; ring

theorem pull_nonzero (A : Transform) {a b : ℝ} (nz : a≠0 ∨ b≠0) :
    value a b (A axis₁)≠0 ∨ value a b (A axis₂)≠0 := by
  by_contra! both
  have zero (x : E) := linear_value A a b (A.symm x)
  simp only [A.apply_symm_apply,both.1,both.2] at zero
  rcases nz with h|h
  · exact h (by simpa [value,axis₁] using zero axis₁)
  · exact h (by simpa [value,axis₂] using zero axis₂)

theorem pull_cap (A : Transform) (h : E) (a b c : ℝ) :
    shift A h ⁻¹' cap a b c =
    cap (value a b (A axis₁)) (value a b (A axis₂)) (c-value a b h) := by
  ext z; change c≤value a b (shift A h z) ↔ _
  rw [shift_value]; change _ ↔ c-value a b h≤_
  exact sub_le_iff_le_add.symm

theorem moved_cap (A : Transform) (h : E) (μ : Measure E) (a b c : ℝ) :
    (transformLaw A h μ).real (cap a b c) =
    μ.real (cap (value a b (A axis₁)) (value a b (A axis₂)) (c-value a b h)) := by
  unfold transformLaw Measure.real
  rw [Measure.map_apply (shift_cont A h).measurable (measurable_cap ..),pull_cap]

theorem region_mono_map (A : Transform) (h : E) {μ : Measure E} {z : E} (hz : z∈Region μ) :
    shift A h z ∈ Region (transformLaw A h μ) := by
  intro a b nz
  rw [moved_cap,shift_value,add_sub_cancel_right]
  exact hz _ _ (pull_nonzero A nz)

theorem undo_shift (A : Transform) (h z : E) : shift A.symm (-(A.symm h)) (shift A h z)=z := by
  simp [shift]

theorem undo_measure (A : Transform) (h : E) (μ : Measure E) :
    transformLaw A.symm (-(A.symm h)) (transformLaw A h μ)=μ := by
  unfold transformLaw
  rw [Measure.map_map (shift_cont ..).measurable (shift_cont ..).measurable]
  have id' : shift A.symm (-(A.symm h)) ∘ shift A h = id := funext (undo_shift A h)
  rw [id',Measure.map_id]

theorem region_affine (A : Transform) (h : E) (μ : Measure E) :
    Region (transformLaw A h μ) = shift A h '' Region μ := by
  ext y; constructor
  · intro hy
    have mem := region_mono_map A.symm (-(A.symm h)) hy
    rw [undo_measure] at mem
    exact ⟨_,mem,by simp [shift]⟩
  · rintro ⟨x,hx,rfl⟩; exact region_mono_map A h hx

theorem supporting_affine (A : Transform) (h : E) {a b c : ℝ}
    (s : Supporting (shift A h '' square) a b c) :
    (transformLaw A h mix).real (cap a b c)=1/4 := by
  rw [moved_cap]; apply dupin_square
  obtain ⟨nz,bound,⟨_,⟨x,hx,rfl⟩,eq⟩⟩ := s
  refine ⟨pull_nonzero A nz,fun z hz => ?_,⟨x,hx,?_⟩⟩
  · have lo := bound _ ⟨z,hz,rfl⟩
    rw [shift_value] at lo
    linarith
  · rw [shift_value] at eq
    linarith

end DupinSquare
end

section
namespace DupinSquare
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

def jacobian (A : Transform) := |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|

def inversePoint (A : Transform) (h w : E) := A.symm (w-h)

def transportedDensity (A : Transform) (h w : E) := jacobian A * mixDensity (inversePoint A h w)

theorem inverse_smooth (A : Transform) (h : E) : ContDiff ℝ ∞ (inversePoint A h) :=
  A.symm.contDiff.comp (contDiff_id.sub contDiff_const)

theorem transported_smooth (A : Transform) (h : E) : ContDiff ℝ ∞ (transportedDensity A h) :=
  contDiff_const.mul (mix_smooth.comp (inverse_smooth A h))

theorem transported_compact (A : Transform) (h : E) : HasCompactSupport (transportedDensity A h) := by
  have H : HasCompactSupport (mixDensity ∘ inversePoint A h) := by
    exact mix_compact.comp_homeomorph ((A.toHomeomorph.trans (Homeomorph.addRight h)).symm)
  exact H.mul_left

local instance affineVolumeHaar : (volume : Measure E).IsAddHaarMeasure :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume))

theorem affine_volume (A : Transform) (h : E) :
    (volume : Measure E).map (shift A h) = ENNReal.ofReal (jacobian A) • volume := by
  let t (x : E) := x+h
  have mp : MeasurePreserving t volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) h.1).prod (measurePreserving_add_right (volume : Measure ℝ) h.2)
  have l := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) A.toLinearEquiv.isUnit_det'.ne_zero
  change volume.map (t ∘ (A : E → E)) = _
  rw [←Measure.map_map mp.measurable A.continuous.measurable]
  change Measure.map t ((volume : Measure E).map A.toLinearEquiv.toLinearMap) = _
  rw [l,Measure.map_smul _ mp.measurable.aemeasurable,mp.map_eq]
  rfl

theorem affine_density_law (A : Transform) (h : E) : transformLaw A h mix =
    volume.withDensity (fun w => ENNReal.ofReal (transportedDensity A h w)) := by
  let g (w : E) := ENNReal.ofReal (mixDensity (inversePoint A h w))
  have gm : Measurable g := ENNReal.measurable_ofReal.comp (mix_smooth.comp (inverse_smooth A h)).continuous.measurable
  have copy : transformLaw A h mix = ((volume : Measure E).map (shift A h)).withDensity g := by
    ext1 s hs
    rw [transformLaw,Measure.map_apply (shift_cont ..).measurable hs,mix_law,
      withDensity_apply _ ((shift_cont ..).measurable hs), withDensity_apply _ hs,
      setLIntegral_map hs gm (shift_cont ..).measurable]
    simp [g,inversePoint,shift]
  rw [copy,affine_volume,withDensity_smul_measure,←withDensity_smul _ gm]
  congr 1
  funext w
  exact (ENNReal.ofReal_mul (abs_nonneg _)).symm

/-- The affine images of the square are precisely the nondegenerate parallelograms.
Each is the quarter-depth region of a smooth compactly supported probability density,
and every exterior supporting halfplane has mass one quarter. -/
theorem every_parallelogram (A : Transform) (h : E) :
    ∃ f : E → ℝ, (∀ z, 0≤f z) ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (f z))) ∧
      Region (volume.withDensity (fun z => ENNReal.ofReal (f z))) = shift A h '' square ∧
      ∀ a b c, Supporting (shift A h '' square) a b c →
        (volume.withDensity (fun z => ENNReal.ofReal (f z))).real (cap a b c) = 1/4 := by
  refine ⟨transportedDensity A h,fun z => mul_nonneg (abs_nonneg _) (mix_nonneg _),
    transported_smooth A h, transported_compact A h,?_⟩
  rw [←affine_density_law]
  refine ⟨⟨?_⟩,by rw [region_affine,region_square],fun _ _ _ => supporting_affine A h⟩
  simp [transformLaw,Measure.map_apply (shift_cont ..).measurable]

end DupinSquare
end
