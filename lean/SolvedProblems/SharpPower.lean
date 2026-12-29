module

public import SolvedProblems.SharpBeta
public import SolvedProblems.SharpPowerConcavity
public import SolvedProblems.SharpRadialProfiles

/-! The radius argument in the power parameter, using the beta law on the levels. -/
@[expose] public section
noncomputable section
namespace IsotropicRadius.Power
open Set MeasureTheory Real Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
variable {m d : ℕ} {f : Space d → ℝ}

def PowerLaw (m : ℕ) (f : Space d → ℝ) : Prop :=
  ∀ {x y : Space d} {r s a b : ℝ}, 0 < r → 0 < s → 0 ≤ a → 0 ≤ b → a+b=1 →
    f 0*r^m ≤ f x → f 0*s^m ≤ f y → f 0*(a*r+b*s)^m ≤ f (a • x+b • y)

theorem combo (power : PowerLaw m f) {r s R a b : ℝ} {x y : Space d}
    (hr : r ∈ Ico (0:ℝ) 1) (hs : s ∈ Ico (0:ℝ) 1)
    (hx : x ∈ K f R (cut m r)) (hy : y ∈ K f R (cut m s))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • x+b • y ∈ K f R (cut m (a*r+b*s)) := by
  refine ⟨convex_closedBall _ _ hx.1 hy.1 ha hb hab,?_⟩
  have hv : a*r+b*s ∈ Ico (0:ℝ) 1 := convex_Ico _ _ hr hs ha hb hab
  change f 0*exp (-cut m (a*r+b*s)) ≤ _
  rw [cut_exp hv.2,show 1-(a*r+b*s)=a*(1-r)+b*(1-s) by linarith]
  apply power (sub_pos.mpr hr.2) (sub_pos.mpr hs.2) ha hb hab
  · rw [← cut_exp hr.2];exact hx.2
  · rw [← cut_exp hs.2];exact hy.2


theorem ratio (power : PowerLaw m f) (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) :
    AntitoneOn (fun s=>layerVol f R (cut m s)/s^d) (Ioo 0 1) := by
  intro s hs t ht hst
  have ht0 := ht.1
  have ht1 := ht.2
  have hs0 := hs.1
  have non : 0≤s/t := div_nonneg hs0.le ht0.le
  have le : s/t≤1 := (div_le_one ht0).mpr hst
  have sub : (s/t) • K f R (cut m t) ⊆ K f R (cut m s) := by
    rintro _ ⟨x,hx,rfl⟩
    have m:=combo power ⟨ht0.le,ht1⟩ ⟨le_rfl,zero_lt_one⟩ hx (center_level hf hR (cut_nonneg ⟨le_rfl,zero_lt_one⟩)) non (sub_nonneg.mpr le) (show s/t+(1-s/t)=1 by ring)
    simpa only [smul_zero,add_zero,mul_zero,div_mul_cancel₀ _ ht0.ne'] using m
  have mm:=measureReal_mono (μ:=volume) sub (level_compact hf R (cut m s)).measure_ne_top
  rw [Measure.real,Measure.addHaar_smul_of_nonneg volume non,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg non _)] at mm
  simp only [finrank_euclideanSpace_fin,div_pow] at mm
  change s^d/t^d*layerVol f R (cut m t)≤layerVol f R (cut m s) at mm
  apply (div_le_div_iff₀ (pow_pos ht0 _) (pow_pos hs0 _)).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos ht0 _)] at mm
  linarith only [mm]

theorem mono (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) (v : Space d) :
    MonotoneOn (fun s=>width f R v (cut m s)) (Ico 0 1) :=
  fun _ hs _ ht h => width_mono hf hR v (cut_nonneg hs) (cut_nonneg ht) (cut_mono m hs ht h)

theorem concave (power : PowerLaw m f) (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) (u : Space d) :
    ConcaveOn ℝ (Ico 0 1) (fun s=>width f R u (cut m s)) := by
  refine ⟨convex_Ico 0 1,?_⟩
  intro s hs t ht a b ha hb hab
  obtain ⟨x,hx,ex⟩:=width_attained hf hR (cut_nonneg (m:=m) hs) u
  obtain ⟨y,hy,ey⟩:=width_attained hf hR (cut_nonneg (m:=m) ht) u
  have m:= width_upper (u:=u) hf (combo power hs ht hx hy ha hb hab)
  simpa [inner_add_right,real_inner_smul_right,ex,ey,smul_eq_mul] using m

theorem support {f : ℝ→ℝ} (conc : ConcaveOn ℝ (Ico 0 1) f) (mon : MonotoneOn f (Ico 0 1)) (init : 0≤f 0) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ A+B*a=f a ∧ ∀ s,s ∈ Ico (0:ℝ) 1 → f s≤A+B*s := by
  let T := (fun s=>(f s-f a)/(s-a)) '' Ioo a 1
  have upper {x : ℝ} (hx : 0≤x) (hxa : x<a) : (f a-f x)/(a-x)∈upperBounds T := by
    rintro _ ⟨z,hz,rfl⟩;exact conc.slope_anti_adjacent ⟨hx,hxa.trans ha1⟩ ⟨(ha.trans hz.1).le,hz.2⟩ hxa hz.1
  have bed : BddAbove T := ⟨_,upper le_rfl ha⟩
  have ne : T.Nonempty := (nonempty_Ioo.mpr ha1).image _
  let B:=sSup T
  have B0 : 0≤B := by
    obtain ⟨z,hz⟩:=ne
    have q:=le_csSup bed hz
    rcases hz with ⟨s,hs,rfl⟩
    exact (div_nonneg (sub_nonneg.mpr (mon ⟨ha.le,ha1⟩ ⟨(ha.trans hs.1).le,hs.2⟩ hs.1.le)) (sub_nonneg.mpr hs.1.le)).trans q
  have b0:=csSup_le ne (upper le_rfl ha)
  change B≤(f a-f 0)/(a-0) at b0
  rw [le_div_iff₀ (by linarith)] at b0
  refine ⟨f a-B*a,B,by linarith,B0,by ring,?_⟩
  intro s hs
  rcases lt_trichotomy s a with h|rfl|h
  · have ub:=csSup_le ne (upper hs.1 h)
    change B≤(f a-f s)/(a-s) at ub
    rw [le_div_iff₀ (sub_pos.mpr h)] at ub
    linarith
  · linarith
  · have lb : (f s-f a)/(s-a)≤B := le_csSup bed ⟨s,⟨h,hs.2⟩,rfl⟩
    rw [div_le_iff₀ (sub_pos.mpr h)] at lb
    linarith

variable {n : ℕ}

theorem truncated_moment {f : Space (n+1) → ℝ} (hm : 0<m) (power : PowerLaw m f) (hf : IsotropicDensity (n+1) f) {R : ℝ} (hR : 0≤R)
    {u : Space (n+1)} (unit : ‖u‖=1) :
    3*(∫ x in closedBall 0 R,⟪u,x⟫^2*f x) ≤ (width f R u (cut m (Power.a (n+1) m)))^2 * (∫ x in closedBall 0 R,f x) := by
  let V:=layerVol f R
  have non (s) : 0≤V s := ENNReal.toReal_nonneg
  have meas : Measurable V := (level_mono hf R).measurable
  have bounded (s : ℝ) (_ : 0<s) : |V s|≤volume.real (closedBall (0:Space (n+1)) R) := by
    rw [abs_of_nonneg (non _)]
    apply measureReal_mono (fun x hx=>hx.1) (isCompact_closedBall ..).measure_ne_top
  have ha := a_mem (n+1) hm
  have w0 : 0≤width f R u (cut m 0) := by
    simpa using (width_upper (u:=u) hf (center_level hf hR (cut_nonneg (m:=m) ⟨le_rfl,zero_lt_one⟩)))
  obtain ⟨A,B,hA,hB,touch,dominates⟩:=support (concave power hf hR u) (mono hf hR u) w0 ha.1 ha.2
  have dir (s : ℝ) (hs : 0<s) :
      (∫ x in K f R s,⟪u,x⟫^2)≤(A+B*Power.u m s)^2/3*V s := by
    have w := dominates (Power.u m s) ⟨(u_mem hm hs).1.le,(u_mem hm hs).2⟩
    rw [cut_u hm] at w
    apply directional_moment (level_compact hf R s) (level_convex hf R s) (level_symm hf R s) unit
    intro x hx
    have hi:=(width_upper (u:=u) hf hx).trans w
    have lo:=(width_upper (u:=u) hf (level_symm hf R s x hx)).trans w
    rw [inner_neg_right] at lo
    exact abs_le.mpr ⟨by linarith,hi⟩
  obtain ⟨ir,hint⟩:= affine (n+1) hm meas bounded non (ratio power hf hR) hA hB
  have cmp : (∫ s,3*(exp (-s)*(∫ x in K f R s,⟪u,x⟫^2)) ∂positiveRay)≤
      ∫ s,(A+B*Power.u m s)^2*(exp (-s)*V s) ∂positiveRay := by
    apply integral_mono_of_nonneg (.of_forall fun s=>by have e:=integral_nonneg (μ:=volume.restrict (K f R s)) (fun x=>sq_nonneg ⟪u,x⟫);positivity) ir
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    linarith only [mul_le_mul_of_nonneg_left (dir s hs) (exp_pos (-s)).le]
  have upper:=cmp.trans hint
  have e1:=level_integral hf R (g:=fun _=>(1:ℝ)) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul] at e1
  have e2:=level_integral hf R (g:=fun x=>⟪u,x⟫^2) ((continuous_const.inner continuous_id (𝕜:=ℝ)).pow 2)
  rw [integral_const_mul,e2,touch] at upper
  change (∫ s,exp (-s)*V s ∂positiveRay)=_ at e1
  rw [e1] at upper
  field_simp [hf.mode_pos.ne'] at upper
  exact (div_le_div_iff_of_pos_right hf.mode_pos).mp upper

theorem full_moment {f : Space (n+1) → ℝ} (hm : 0<m) (power : PowerLaw m f) (hf : IsotropicDensity (n+1) f) {u : Space (n+1)} (unit : ‖u‖=1) {b : ℝ}
    (bound : ∀ x, f 0*exp (-cut m (Power.a (n+1) m))≤f x → ⟪u,x⟫≤b) : √3≤b := by
  have le (k : ℕ) : 3*(∫ x in closedBall 0 (k:ℝ),⟪u,x⟫^2*f x)≤b^2 := by
    have low:=truncated_moment hm power hf (R:=(k:ℝ)) (by positivity) unit
    obtain ⟨x,hx,e⟩:=width_attained hf (R:=(k:ℝ)) (by positivity) (cut_nonneg (m:=m) ⟨(a_mem (n+1) hm).1.le,(a_mem (n+1) hm).2⟩) u
    have wle : width f k u (cut m (Power.a (n+1) m))≤b := e ▸ bound x hx.2
    have wn : 0≤width f k u (cut m (Power.a (n+1) m)) := by simpa using (width_upper (u:=u) hf (center_level hf (by positivity : 0≤(k:ℝ)) (cut_nonneg (m:=m) ⟨(a_mem (n+1) hm).1.le,(a_mem (n+1) hm).2⟩)))
    have massBound : (∫ x in closedBall 0 (k:ℝ),f x)≤1 := by rw [←hf.mass];exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
    apply low.trans
    simpa using mul_le_mul (sq_le_sq' (by linarith) wle) massBound (integral_nonneg hf.nonneg) (sq_nonneg b)
  let C:=fun k : ℕ=> closedBall (0:Space (n+1)) (k:ℝ)
  have union : ⋃ k,C k=univ := by
    ext x;constructor
    · intro _;trivial
    · intro _;obtain ⟨k,hk⟩:=exists_nat_ge ‖x‖;exact mem_iUnion.mpr ⟨k,by simpa [C,mem_closedBall,dist_zero_right] using hk⟩
  have limit:=tendsto_setIntegral_of_monotone (f:=fun x=>⟪u,x⟫^2*f x) (fun k : ℕ=>(isClosed_closedBall (x:=(0:Space (n+1))) (ε:=(k:ℝ))).measurableSet)
    (show Monotone C from fun i j h=>closedBall_subset_closedBall (Nat.cast_le.mpr h)) (hf.integrableSecond u).integrableOn
  rw [union,setIntegral_univ,hf.isotropic,unit,one_pow] at limit
  have endpt:=(le_of_tendsto (limit.const_mul 3) (.of_forall le))
  have bp := bound 0 (show f 0*exp (-cut m (Power.a (n+1) m))≤f 0 from (center_level hf (R:=0) le_rfl (cut_nonneg (m:=m) ⟨(a_mem (n+1) hm).1.le,(a_mem (n+1) hm).2⟩)).2)
  simp only [inner_zero_right] at bp
  apply (Real.sqrt_le_iff).mpr
  exact ⟨bp,by linarith⟩

/-- The relative lower bound on the closed Euclidean ball, in every positive dimension. -/
theorem relative_bound {f : Space (n+1) → ℝ} (hm : 0<m) (power : PowerLaw m f) (hf : IsotropicDensity (n+1) f) (x : Space (n+1)) (hx : ‖x‖≤√3) :
    exp (-cut m (Power.a (n+1) m))*f 0≤f x := by
  let S:=f ⁻¹' Ici (f 0*exp (-cut m (Power.a (n+1) m)))
  have cv : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    let R:=max ‖y‖ ‖z‖
    have ky:y∈K f R (cut m (Power.a (n+1) m)) := ⟨by simp [R,mem_closedBall,dist_zero_right],hy⟩
    have kz:z∈K f R (cut m (Power.a (n+1) m)) := ⟨by simp [R,mem_closedBall,dist_zero_right],hz⟩
    exact (level_convex hf R _ ky kz ha hb hab).2
  have mem : x∈S := by
    by_contra outside
    obtain ⟨g,c,small,large⟩:=geometric_hahn_banach_closed_point cv (hf.usc.isClosed_preimage _) outside
    let v:=(InnerProductSpace.toDual ℝ (Space (n+1))).symm g
    have ev (y : Space (n+1)) : ⟪v,y⟫=g y := InnerProductSpace.toDual_symm_apply
    have zS : 0∈S := (center_level hf (R:=0) le_rfl (cut_nonneg (m:=m) ⟨(a_mem (n+1) hm).1.le,(a_mem (n+1) hm).2⟩)).2
    have cp:=small 0 zS
    rw [map_zero] at cp
    have vn : v≠0 := by intro vz;have z:=ev x;rw [vz,inner_zero_left] at z;linarith
    have vp:=norm_pos_iff.mpr vn
    let u:=‖v‖⁻¹ • v
    have un : ‖u‖=1 := by simp [u,norm_smul,vp.ne']
    have eval (y) : ⟪u,y⟫=‖v‖⁻¹*g y := by rw [real_inner_smul_left,ev]
    have ge:=full_moment (u:=u) hm power hf un (b:=‖v‖⁻¹*c) (by intro y hy;rw [eval];exact mul_le_mul_of_nonneg_left (small y hy).le (inv_pos.mpr vp).le)
    have xlt : ‖v‖⁻¹*c<⟪u,x⟫ := by rw [eval];exact mul_lt_mul_of_pos_left large (inv_pos.mpr vp)
    have norm:=real_inner_le_norm u x
    rw [un,one_mul] at norm
    linarith
  simpa only [mul_comm (exp _) (f 0)] using (show f 0*exp (-cut m (Power.a (n+1) m))≤f x from mem)

end IsotropicRadius.Power
namespace IsotropicRadius.Power
open Real Metric Set

/-- The relative density profile on the entire closed ball. -/
theorem profile {n m : ℕ} {f : Space (n+1) → ℝ}
    (hm : 0<m) (power : PowerLaw m f) (hf : IsotropicDensity (n+1) f) (x : Space (n+1)) (hx : ‖x‖ ≤ √3) :
    (1-a (n+1) m * ‖x‖ / √3)^m ≤ f x / f 0 := by
  have hr : 0 < √3 := by positivity
  by_cases hz : x = 0
  · simp [hz, hf.mode_pos.ne']
  have hn := norm_pos_iff.mpr hz
  let y := (√3 / ‖x‖) • x
  let t := ‖x‖ / √3
  have yn : ‖y‖ = √3 := by
    simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hn)]
    exact div_mul_cancel₀ _ hn.ne'
  have hy : y ∈ K f (√3) (cut m (Power.a (n+1) m)) :=
    ⟨by simp [mem_closedBall, yn], by simpa [mul_comm] using relative_bound hm power hf y yn.le⟩
  have ht : t ≤ 1 := (div_le_one hr).mpr hx
  have ha := a_mem (n+1) hm
  have hc := combo power ⟨ha.1.le,ha.2⟩ ⟨le_rfl,zero_lt_one⟩ hy
    (center_level hf hr.le (cut_nonneg ⟨le_rfl,zero_lt_one⟩))
    (div_pos hn hr).le (sub_nonneg.mpr ht) (show t + (1-t) = 1 by ring)
  have ty : t • y = x := by
    unfold y
    rw [smul_smul, show t * (√3 / ‖x‖) = 1 by
      rw [div_mul_div_cancel₀ hr.ne', div_self hn.ne'], one_smul]
  apply (le_div_iff₀ hf.mode_pos).mpr
  have hh := hc.2
  change f 0 * exp (-cut m (t * a (n+1) m + (1-t) * 0)) ≤ f (t • y + (1-t) • (0 : Space (n+1))) at hh
  rw [ty, smul_zero, add_zero, mul_zero, add_zero,cut_exp
    ((mul_le_of_le_one_left ha.1.le ht).trans_lt ha.2),
    show t * a (n+1) m = a (n+1) m * ‖x‖ / √3 by unfold t; ring, mul_comm] at hh
  exact hh

end IsotropicRadius.Power
namespace RadiusSections
open IsotropicRadius MeasureTheory Real Set

/-- The power lower envelope for the ratio to the central section. -/
theorem power_section {n k : ℕ} {K : Set (Space (n+1) × Space k)}
    (hk : 0<k) (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ p ∈ K, -p ∈ K)
    (vol : volume.real K = 1) {L : ℝ} (hL : 0 < L) (isot : BodyIsotropy K L)
    (y : Space (n+1)) (hy : ‖y‖ ≤ √3 * L) :
    (1-Power.a (n+1) k * (‖y‖ / L) / √3)^k ≤ sectionVolume K y / sectionVolume K 0 := by
  have hn : ‖L⁻¹ • y‖ = ‖y‖ / L := by
    simp [norm_smul, abs_of_pos hL, div_eq_mul_inv, mul_comm]
  have law : Power.PowerLaw k (normalizedSection K L) := by
    intro x z r s a b
    exact power_combination ck cv hL hk
  have h := Power.profile hk law (section_density ck cv sym vol hL isot) (L⁻¹ • y)
    (by rw [hn]; exact (div_le_iff₀ hL).mpr hy)
  rw [hn, normalizedSection, normalizedSection, smul_zero, smul_smul, mul_inv_cancel₀ hL.ne',
    one_smul, mul_div_mul_left _ _ (pow_ne_zero _ hL.ne')] at h
  exact h

end RadiusSections
