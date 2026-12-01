module

public import SolvedProblems.SharpSectionTransport
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace RadiusSections
open Set MeasureTheory Real Filter Topology
def ConcaveDensity (f : ℝ→ℝ) := ∀ (x y a b : ℝ),0<a→0<b→a+b=1→(f x)^a*(f y)^b≤f (a*x+b*y)

theorem positivity_interval {f : ℝ→ℝ} (nn : ∀ x,0≤f x) (conc : ConcaveDensity f) (intg : Integrable f)
    (mpos : 0<∫ x,f x) (lower : BddBelow {x | 0<f x}) (upper : BddAbove {x | 0<f x}) :
    ∃ a b : ℝ, a<b ∧ (∀ x∈Ioo a b,0<f x) ∧ ContinuousOn f (Ioo a b) ∧ (∫ x in a..b,f x)=∫ x,f x := by
  let S:={x | 0<f x}
  have nS : S.Nonempty := by
    by_contra! he
    have zero : f=(fun _=>0) := funext fun x=>le_antisymm (le_of_not_gt (fun hx=> (Set.nonempty_iff_ne_empty.mp (show S.Nonempty from ⟨x,hx⟩)) he)) (nn _)
    rw [zero] at mpos;simp at mpos
  have cs : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl|ha
    · have : b=1 := by linarith
      simpa [this] using hy
    rcases hb.eq_or_lt with rfl|hb
    · have : a=1 := by linarith
      simpa [this] using hx
    exact (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)).trans_le (conc x y a b ha hb hab)
  let a:=sInf S
  let b:=sSup S
  have inPos : Ioo a b⊆S := by
    intro x hx
    obtain ⟨l,hl,hlx⟩:=exists_lt_of_csInf_lt nS hx.1
    obtain ⟨r,hr,hxr⟩:=exists_lt_of_lt_csSup nS hx.2
    exact cs.ordConnected.out hl hr ⟨hlx.le,hxr.le⟩
  have inc : S⊆Icc a b := fun x hx=>⟨csInf_le lower hx,le_csSup upper hx⟩
  have mass : (∫ t in Icc a b, f t)=∫ t,f t := by
    rw [←integral_indicator measurableSet_Icc]
    apply integral_congr_ae;filter_upwards with x
    by_cases hx : x∈Icc a b
    · simp [hx]
    · have z : f x=0 := (le_of_not_gt (fun h=>hx (inc h))).antisymm (nn _)
      simp [hx,z]
  have ab : a<b := by
    by_contra! hb
    have eq : b=a := hb.antisymm (csInf_le_csSup nS lower upper)
    rw [eq,Icc_self] at mass;simp at mass;linarith
  have lc : ConcaveOn ℝ S (fun x=>log (f x)) := by
    refine ⟨cs,?_⟩
    intro x hx y hy u v hu hv huv
    rcases hu.eq_or_lt with rfl|hu
    · have : v=1 := by linarith
      simp [this]
    rcases hv.eq_or_lt with rfl|hv
    · have : u=1 := by linarith
      simp [this]
    have h:=log_le_log (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)) (conc x y u v hu hv huv)
    simpa only [log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne',log_rpow hx,log_rpow hy,smul_eq_mul] using h
  have cc := continuous_exp.comp_continuousOn (lc.continuousOn_interior.mono (interior_maximal inPos isOpen_Ioo))
  refine ⟨a,b,ab,inPos,cc.congr (fun x hx=>(exp_log (inPos hx)).symm),?_⟩
  rw [intervalIntegral.integral_of_le ab.le,←integral_Icc_eq_integral_Ioc,mass]

theorem prekopa {f g h : ℝ→ℝ} (nf : ∀ x,0≤f x) (ng : ∀ x,0≤g x) (nh : ∀ x,0≤h x)
    (if' : Integrable f) (ig : Integrable g) (ih : Integrable h) (cf : ConcaveDensity f) (cg : ConcaveDensity g)
    (fl : BddBelow {x | 0<f x}) (fu : BddAbove {x | 0<f x}) (gl : BddBelow {x | 0<g x}) (gu : BddAbove {x | 0<g x})
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (cross : ∀ x y, (f x)^u*(g y)^v≤h (u*x+v*y)) :
    (∫ x,f x)^u*(∫ y,g y)^v≤∫ z,h z := by
  have nf0 : 0≤∫ x,f x := integral_nonneg nf
  have ng0 : 0≤∫ x,g x := integral_nonneg ng
  rcases nf0.eq_or_lt with z|fp
  · rw [←z,zero_rpow hu.ne',zero_mul];exact integral_nonneg nh
  rcases ng0.eq_or_lt with z|gp
  · rw [←z,zero_rpow hv.ne',mul_zero];exact integral_nonneg nh
  obtain ⟨a,b,ab,pf,fc,fmass⟩:=positivity_interval nf cf if' fp fl fu
  obtain ⟨c,d,cd,pg,gc,gmass⟩:=positivity_interval ng cg ig gp gl gu
  let left:=fun (l r e : ℝ)=>l+e*(r-l)/3
  let right:=fun (l r e : ℝ)=>r-e*(r-l)/3
  have sub {l r e : ℝ} (lr:l<r) (he:e∈Ioo 0 1) :
      left l r e<right l r e ∧ Icc (left l r e) (right l r e)⊆Ioo l r := by
    have p:=mul_pos he.1 (sub_pos.mpr lr)
    have q:=mul_lt_mul_of_pos_right he.2 (sub_pos.mpr lr)
    dsimp [left,right];constructor
    · linarith
    · rintro x ⟨h1,h2⟩;exact ⟨by linarith,by linarith⟩
  have bound {e : ℝ} (he:e∈Ioo 0 1) :
      (∫ x in left a b e..right a b e,f x)^u * (∫ x in left c d e..right c d e,g x)^v≤∫ z,h z := by
    have s:=sub ab he
    have t:=sub cd he
    exact prekopa_intervals s.1 t.1 (fc.mono s.2) (gc.mono t.2) (fun x hx=>pf x (s.2 hx)) (fun x hx=>pg x (t.2 hx))
      ih nh hu hv sum (fun x _ y _=>cross x y)
  have continuousInt {g : ℝ→ℝ} (gi : Integrable g) (l r : ℝ) :
      Continuous (fun e=>∫ x in left l r e..right l r e,g x) := by
    let G:=fun y=>∫ x in (0:ℝ)..y,g x
    have cG : Continuous G := intervalIntegral.continuous_primitive (fun a b=>gi.intervalIntegrable) 0
    have eq (e : ℝ) : (∫ x in left l r e..right l r e,g x)=G (right l r e)-G (left l r e) := by
      have h:=intervalIntegral.integral_add_adjacent_intervals (gi.intervalIntegrable (a:=0) (b:=left l r e)) (gi.intervalIntegrable (b:=right l r e))
      dsimp [G];linarith only [h]
    simp_rw [eq];apply Continuous.sub <;> apply cG.comp <;> dsimp [left,right] <;> fun_prop
  have cont := ((continuousInt if' a b).rpow_const fun _=>Or.inr hu.le).mul ((continuousInt ig c d).rpow_const fun _=>Or.inr hv.le)
  have close : (0:ℝ)∈closure (Ioo 0 1) := by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)];simp
  have h:=(closure_minimal (t:={e : ℝ | (∫ x in left a b e..right a b e,f x)^u*(∫ x in left c d e..right c d e,g x)^v≤∫ z,h z}) (fun e he=>bound he) (isClosed_le cont continuous_const)) close
  change (∫ x in left a b 0..right a b 0,f x)^u*(∫ x in left c d 0..right c d 0,g x)^v≤_ at h
  simpa [left,right,fmass,gmass] using h

end RadiusSections
