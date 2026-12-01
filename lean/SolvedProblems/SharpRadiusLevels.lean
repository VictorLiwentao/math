module

public import SolvedProblems.SharpRadiusGeometry
public import SolvedProblems.SharpRadiusGamma
public import Mathlib.Analysis.Convex.Slope

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Set MeasureTheory Real Metric
open scoped RealInnerProductSpace Pointwise
variable {d : ℕ} {f : Space d→ℝ}

def K (f : Space d→ℝ) (R s : ℝ) := closedBall 0 R ∩ f ⁻¹' Ici (f 0*exp (-s))
def layerVol (f : Space d→ℝ) (R s : ℝ) := volume.real (K f R s)
def width (f : Space d→ℝ) (R : ℝ) (u : Space d) (s : ℝ) := sSup ((fun x=>⟪u,x⟫) '' K f R s)

theorem level_compact (hf : IsotropicDensity d f) (R s : ℝ) : IsCompact (K f R s) :=
  (isCompact_closedBall ..).inter_right (hf.usc.isClosed_preimage _)

theorem center_level (hf : IsotropicDensity d f) {R s : ℝ} (hR : 0≤R) (hs : 0≤s) : 0∈K f R s := by
  refine ⟨by simpa using hR,?_⟩
  change f 0*exp (-s)≤f 0
  simpa using mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith : -s≤0)) (hf.nonneg 0)

theorem level_subset (hf : IsotropicDensity d f) (R : ℝ) {s t : ℝ} (hst : s≤t) : K f R s⊆K f R t := by
  intro x hx;exact ⟨hx.1,(mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hst)) (hf.nonneg 0)).trans hx.2⟩

theorem level_combo (hf : IsotropicDensity d f) {R s t a b : ℝ} {x y : Space d}
    (hx : x∈K f R s) (hy : y∈K f R t) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a • x+b • y∈K f R (a*s+b*t) := by
  rcases ha.eq_or_lt with rfl|ha
  · have : b=1 := by linarith
    simpa [this] using hy
  rcases hb.eq_or_lt with rfl|hb
  · have : a=1 := by linarith
    simpa [this] using hx
  refine ⟨(convex_closedBall (0:Space d) R) hx.1 hy.1 ha.le hb.le hab,?_⟩
  change _≤f _
  have mix:=hf.logConcave x y a b ha hb hab
  apply le_trans _ mix
  have l:=Real.rpow_le_rpow (mul_nonneg (hf.nonneg 0) (exp_pos _).le) hx.2 ha.le
  have r:=Real.rpow_le_rpow (mul_nonneg (hf.nonneg 0) (exp_pos _).le) hy.2 hb.le
  have p:=mul_le_mul l r (Real.rpow_nonneg (mul_nonneg (hf.nonneg 0) (exp_pos _).le) _) (Real.rpow_nonneg (hf.nonneg x) _)
  rw [Real.mul_rpow (hf.nonneg 0) (exp_pos _).le,Real.mul_rpow (hf.nonneg 0) (exp_pos _).le,
    ←Real.exp_mul,←Real.exp_mul,mul_mul_mul_comm,←Real.rpow_add hf.mode_pos,hab,Real.rpow_one,←Real.exp_add] at p
  convert p using 2 <;> ring

theorem level_convex (hf : IsotropicDensity d f) (R s : ℝ) : Convex ℝ (K f R s) := by
  intro x hx y hy a b ha hb h
  convert level_combo hf hx hy ha hb h using 2
  rw [←add_mul,h,one_mul]

theorem level_symm (hf : IsotropicDensity d f) (R s : ℝ) (x : Space d) (hx : x∈K f R s) : -x∈K f R s := by
  refine ⟨by simpa [mem_closedBall,dist_zero_right] using hx.1,?_⟩
  change _≤f (-x);rw [hf.even];exact hx.2

theorem level_mono (hf : IsotropicDensity d f) (R : ℝ) : Monotone (layerVol f R) := fun s t h=>
  measureReal_mono (level_subset hf R h) (level_compact hf R t).measure_ne_top

theorem level_ratio (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) :
    AntitoneOn (fun s=>layerVol f R s/s^d) (Ioi 0) := by
  intro s hs t ht hst
  change 0<s at hs
  change 0<t at ht
  have non : 0≤s/t := div_nonneg hs.le ht.le
  have le : s/t≤1 := (div_le_one ht).mpr hst
  have sub : (s/t) • K f R t ⊆ K f R s := by
    rintro _ ⟨x,hx,rfl⟩
    have m:=level_combo hf hx (center_level hf hR (s:=0) le_rfl) non (sub_nonneg.mpr le) (show s/t+(1-s/t)=1 by ring)
    simpa only [smul_zero,add_zero,mul_zero,div_mul_cancel₀ _ ht.ne'] using m
  have m:=measureReal_mono (μ:=volume) sub (level_compact hf R s).measure_ne_top
  rw [Measure.real,Measure.addHaar_smul_of_nonneg volume non,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg non _)] at m
  simp only [finrank_euclideanSpace_fin,div_pow] at m
  change s^d/t^d*layerVol f R t≤layerVol f R s at m
  apply (div_le_div_iff₀ (pow_pos ht _) (pow_pos hs _)).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos ht _)] at m
  linarith only [m]

theorem width_attained (hf : IsotropicDensity d f) {R s : ℝ} (hR : 0≤R) (hs : 0≤s) (u : Space d) :
    ∃ x∈K f R s,⟪u,x⟫=width f R u s := by
  have compact : IsCompact ((fun x : Space d=>⟪u,x⟫) '' K f R s) := (level_compact hf R s).image (continuous_const.inner continuous_id (𝕜:=ℝ))
  exact compact.sSup_mem (Set.Nonempty.image _ ⟨0,center_level hf hR hs⟩)

theorem width_upper (hf : IsotropicDensity d f) {R s : ℝ} {x u : Space d} (hx : x∈K f R s) :
    ⟪u,x⟫≤width f R u s := le_csSup ((level_compact hf R s).image (continuous_const.inner continuous_id (𝕜:=ℝ))).bddAbove ⟨x,hx,rfl⟩

theorem width_mono (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) (u : Space d) :
    MonotoneOn (width f R u) (Ici 0) := by
  intro s hs t ht h
  obtain ⟨x,hx,e⟩:=width_attained hf hR hs u
  rw [←e];exact width_upper hf (level_subset hf R h hx)

theorem width_concave (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) (u : Space d) :
    ConcaveOn ℝ (Ici 0) (width f R u) := by
  refine ⟨convex_Ici 0,?_⟩
  intro s hs t ht a b ha hb hab
  obtain ⟨x,hx,ex⟩:=width_attained hf hR hs u
  obtain ⟨y,hy,ey⟩:=width_attained hf hR ht u
  have m:= width_upper (u:=u) hf (level_combo hf hx hy ha hb hab)
  simpa [inner_add_right,real_inner_smul_right,ex,ey,smul_eq_mul] using m

theorem supporting_line {f : ℝ→ℝ} (conc : ConcaveOn ℝ (Ici 0) f) (mon : MonotoneOn f (Ici 0)) (init : 0≤f 0) {a : ℝ} (ha : 0<a) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ A+B*a=f a ∧ ∀ s,0≤s→f s≤A+B*s := by
  let T := (fun s=>(f s-f a)/(s-a)) '' Ioi a
  have upper {x : ℝ} (hx : 0≤x) (hxa : x<a) : (f a-f x)/(a-x)∈upperBounds T := by
    rintro _ ⟨z,hz,rfl⟩;exact conc.slope_anti_adjacent hx (show 0≤z by linarith [show a<z from hz]) hxa hz
  have bed : BddAbove T := ⟨_,upper le_rfl ha⟩
  have ne : T.Nonempty := (nonempty_Ioi).image _
  let B:=sSup T
  have B0 : 0≤B := by
    obtain ⟨z,hz⟩:=ne
    have q:=le_csSup bed hz
    rcases hz with ⟨s,hs,rfl⟩
    exact (div_nonneg (sub_nonneg.mpr (mon ha.le (ha.trans hs).le hs.le)) (sub_nonneg.mpr hs.le)).trans q
  have b0:=csSup_le ne (upper le_rfl ha)
  change B≤(f a-f 0)/(a-0) at b0
  rw [le_div_iff₀ (by linarith)] at b0
  refine ⟨f a-B*a,B,by linarith,B0,by ring,?_⟩
  intro s hs
  rcases lt_trichotomy s a with h|rfl|h
  · have ub:=csSup_le ne (upper hs h)
    change B≤(f a-f s)/(a-s) at ub
    rw [le_div_iff₀ (sub_pos.mpr h)] at ub
    linarith
  · linarith
  · have lb : (f s-f a)/(s-a)≤B := le_csSup bed ⟨s,h,rfl⟩
    rw [div_le_iff₀ (sub_pos.mpr h)] at lb
    linarith

end IsotropicRadius
