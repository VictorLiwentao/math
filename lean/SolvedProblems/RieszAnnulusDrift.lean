module
public import SolvedProblems.RieszBallAnnulus
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Real Set Filter MeasureTheory Topology

theorem shellPressure_lower {R r z:ℝ} (hr:0<r) (hz:0<z) (hR:r≤R) (hZ:z≤R) (hn:r≠z) :
    1/(4*R^2)≤shellAverage r z := by
  have rp := hr.trans_le hR
  let d := fun t:ℝ=>r^2+z^2-2*r*z*t
  have dpos (t) (ht:t∈Icc (-1:ℝ) 1) : 0<d t := by
    dsimp [d]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),mul_nonneg (show 0≤2*r*z by positivity) (sub_nonneg.mpr ht.2)]
  have dub (t) (ht:t∈Icc (-1:ℝ) 1) : d t≤4*R^2 := by
    dsimp [d]
    have s : r+z≤2*R := by linarith
    nlinarith [mul_nonneg (show 0≤2*r*z by positivity) (show 0≤t+1 by linarith [ht.1]),
      sq_le_sq₀ (by positivity : 0≤r+z) (by positivity : 0≤2*R) |>.mpr s]
  have hc : ContinuousOn (fun t=>1/d t) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact continuousOn_const.div (by dsimp [d];fun_prop) (fun t ht=>(dpos _ ht).ne')
  have h := intervalIntegral.integral_mono_on (μ:=volume) (a:=(-1:ℝ)) (b:=1) (by norm_num)
    (intervalIntegrable_const (c:=(1/(4*R^2):ℝ))) hc.intervalIntegrable
    (fun t ht=>one_div_le_one_div_of_le (dpos t ht) (dub t ht))
  simp only [intervalIntegral.integral_const,sub_neg_eq_add,one_add_one_eq_two,smul_eq_mul] at h
  change 1/(4*R^2)≤(∫ t in (-1:ℝ)..1,1/d t)/2
  linarith

theorem uniform_shellFlux_bound {R z r:ℝ} (hz:0<z) (hZ:z≤R) (hr:0≤r) (hR:r≤R) :
    shellFlux z r≤ -(r^3)/(12*R^2) := by
  let F := fun x=>shellFlux z x+x^3/(12*R^2)
  let v := fun x=>-(x^2)*shellAverage x z+3*x^2/(12*R^2)
  have rp := hz.trans_le hZ
  have fc : Continuous F := (shellFlux_continuous z).add ((continuous_id.pow 3).div_const _)
  have d (x:ℝ) (hx:0<x) (hn:x≠z) : HasDerivAt F (v x) x := by
    convert (shellFlux_deriv hx hz hn).add (((hasDerivAt_id x).pow 3).div_const (12*R^2)) using 1
    · rfl
    · simp [v]
  have mono (x y:ℝ) (px:0≤x) (xy:x≤y) (yr:y≤R) (apart:∀u∈Ioo x y,u≠z) : F y≤F x := by
    rcases xy.eq_or_lt with rfl|lt
    · exact le_rfl
    obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope F v lt fc.continuousOn
      (fun u hu=>d u (px.trans_lt hu.1) (apart _ hu))
    have pu:=px.trans_lt hu.1
    have h := shellPressure_lower pu hz (hu.2.le.trans yr) hZ (apart u hu)
    have vneg : v u≤0 := by
      have id : 3*u^2/(12*R^2)=u^2*(1/(4*R^2)) := by ring
      dsimp only [v];rw [id]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg u)]
    rw [eq] at vneg
    exact le_of_not_gt (fun hf=>(not_lt_of_ge vneg) (div_pos (sub_pos.mpr hf) (sub_pos.mpr lt)))
  have u0 : shellFlux z 0=0 := by simp [shellFlux,radialNumerator,logPrimitive,log_neg_eq_log]
  have b : F r≤F 0 := by
    rcases le_total r z with rz|zr
    · exact mono 0 r le_rfl hr hR (fun u hu=>(hu.2.trans_le rz).ne)
    · exact (mono z r hz.le zr hR (fun u hu=>hu.1.ne')).trans (mono 0 z le_rfl hz.le hZ (fun u hu=>hu.2.ne))
  dsimp only [F] at b
  norm_num [u0] at b
  rw [neg_div]
  linarith

theorem uniform_logKernel_drop {R z r s:ℝ} (hz:0<z) (hZ:z≤R) (hr:0<r) (hrs:r<s) (hs:s≤R) :
    logKernel s z+s^2/(24*R^2)≤logKernel r z+r^2/(24*R^2) := by
  let F := fun x=>logKernel x z+x^2/(24*R^2)
  let v := fun x=>shellFlux z x/x^2+2*x/(24*R^2)
  have d (x:ℝ) (hx:0<x) : HasDerivAt F (v x) x := by
    convert (logKernel_deriv hx.ne' z).add (((hasDerivAt_id x).pow 2).div_const (24*R^2)) using 1
    · rfl
    · simp [v]
  obtain ⟨u,hu,eq⟩:=exists_hasDerivAt_eq_slope F v hrs
    (fun x hx=>(d x (hr.trans_le hx.1)).continuousAt.continuousWithinAt) (fun x hx=>d x (hr.trans hx.1))
  have pu := hr.trans hu.1
  have q := uniform_shellFlux_bound hz hZ pu.le (hu.2.le.trans hs)
  have h : v u≤0 := by
    dsimp only [v]
    have div := div_le_div_of_nonneg_right q (sq_nonneg u)
    calc
      _ ≤ (-(u^3)/(12*R^2))/u^2+2*u/(24*R^2) := by linarith
      _ = 0 := by field_simp [pu.ne',(hz.trans_le hZ).ne'];ring
  rw [eq] at h
  exact le_of_not_gt (fun hf=>(not_lt_of_ge h) (div_pos (sub_pos.mpr hf) (sub_pos.mpr hrs)))

end RieszAnnulus
