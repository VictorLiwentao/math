module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Set Filter Topology
theorem interval_mvt {a b l r : ℝ} (F v : ℝ→ℝ) (Fc:ContinuousOn F (Icc a b))
    (Fv:∀ x∈Ioo a b, HasDerivAt F (v x) x) (hl:a≤l) (h:l<r) (hr:r≤b) :
    ∃ x∈Ioo l r,v x=(F r-F l)/(r-l) :=
  exists_hasDerivAt_eq_slope F v h (Fc.mono (Icc_subset_Icc hl hr))
    (fun x hx=>Fv x (Ioo_subset_Ioo hl hr hx))

theorem pos_of_flux {a b : ℝ} (F v q w D : ℝ→ℝ)
    (Fv : ∀ x∈Ioo a b, HasDerivAt F (v x) x)
    (qv : ∀ x∈Ioo a b, q x=w x*v x) (qD : ∀ x∈Ioo a b, HasDerivAt q (D x) x)
    (nonneg : ∀ x∈Ioo a b,0≤F x) (nonzero : ∃ x∈Ioo a b,D x≠0) : ∃ x∈Ioo a b,0<F x := by
  by_contra! h
  have fzero (x) (hx:x∈Ioo a b) : F x=0 := le_antisymm (h x hx) (nonneg x hx)
  have vzero (x) (hx:x∈Ioo a b) : v x=0 := by
    have eq : F =ᶠ[𝓝 x] fun _=>0 := by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy;exact fzero y hy
    have hz := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq eq
    exact (Fv x hx).unique hz
  obtain ⟨x,hx,hn⟩:=nonzero
  have eq : q =ᶠ[𝓝 x] fun _=>0 := by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy;rw [qv y hy,vzero y hy,mul_zero]
  exact hn ((qD _ hx).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq eq))

/-- Two separated zero contacts with zero flux are impossible if the flux derivative
has one interval of positive sign and is nonzero somewhere. -/
theorem no_contact_gap {a b : ℝ} (F v q w D : ℝ→ℝ)
    (Fc:ContinuousOn F (Icc a b)) (qc:ContinuousOn q (Icc a b))
    (Fv : ∀ x∈Ioo a b, HasDerivAt F (v x) x)
    (qv : ∀ x∈Ioo a b, q x=w x*v x) (wp : ∀ x∈Ioo a b,0<w x)
    (qD : ∀ x∈Ioo a b, HasDerivAt q (D x) x)
    (nonneg : ∀ x∈Ioo a b,0≤F x) (Fa:F a=0) (Fb:F b=0) (qa:q a=0) (qb:q b=0)
    (nonzero : ∃ x∈Ioo a b,D x≠0)
    (noDip : ∀ x y z : ℝ,a<x → x<y → y<z → z<b → 0<D x → 0<D z → 0≤D y) : False := by
  obtain ⟨x,hx,hpos⟩:=pos_of_flux F v q w D Fv qv qD nonneg nonzero
  obtain ⟨i,hi,vi⟩:=interval_mvt F v Fc Fv le_rfl hx.1 hx.2.le
  obtain ⟨j,hj,vj⟩:=interval_mvt F v Fc Fv hx.1.le hx.2 le_rfl
  have ij := hi.2.trans hj.1
  have ia : i∈Ioo a b:= ⟨hi.1,hi.2.trans hx.2⟩
  have ja : j∈Ioo a b:= ⟨hx.1.trans hj.1,hj.2⟩
  have pi : 0<q i := by rw [qv i ia,vi,Fa];exact mul_pos (wp i ia) (div_pos (by linarith) (sub_pos.mpr hx.1))
  have nj : q j<0 := by rw [qv j ja,vj,Fb];exact mul_neg_of_pos_of_neg (wp j ja) (div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx.2))
  obtain ⟨u,hu,du⟩:=interval_mvt q D qc qD le_rfl ia.1 ia.2.le
  obtain ⟨t,ht,dt⟩:=interval_mvt q D qc qD ia.1.le ij ja.2.le
  obtain ⟨z,hz,dz⟩:=interval_mvt q D qc qD ja.1.le ja.2 le_rfl
  have pu : 0<D u := by rw [du,qa];exact div_pos (by linarith) (sub_pos.mpr ia.1)
  have pz : 0<D z := by rw [dz,qb];exact div_pos (by linarith) (sub_pos.mpr ja.2)
  have nt : D t<0 := by rw [dt];exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ij)
  exact (not_le_of_gt nt) (noDip u t z hu.1 (hu.2.trans ht.1) (ht.2.trans hz.1) hz.2 pu pz)

/-- A gap from zero to the first positive contact is likewise impossible when positive
flux derivative cannot occur after a point of negative flux derivative. -/
theorem no_initial_gap {a b : ℝ} (F v q w D : ℝ→ℝ)
    (Fc:ContinuousOn F (Icc a b)) (qc:ContinuousOn q (Icc a b))
    (Fv : ∀ x∈Ioo a b, HasDerivAt F (v x) x)
    (qv : ∀ x∈Ioo a b, q x=w x*v x) (wp : ∀ x∈Ioo a b,0<w x)
    (qD : ∀ x∈Ioo a b, HasDerivAt q (D x) x)
    (nonneg : ∀ x∈Ioo a b,0≤F x) (Fb:F b=0) (qa:q a=0) (qb:q b=0)
    (nonzero : ∃ x∈Ioo a b,D x≠0)
    (noRise : ∀ y z : ℝ,a<y → y<z → z<b → D y<0 → D z≤0) : False := by
  obtain ⟨x,hx,hpos⟩:=pos_of_flux F v q w D Fv qv qD nonneg nonzero
  obtain ⟨j,hj,vj⟩:=interval_mvt F v Fc Fv hx.1.le hx.2 le_rfl
  have ja : j∈Ioo a b:= ⟨hx.1.trans hj.1,hj.2⟩
  have nj : q j<0 := by rw [qv j ja,vj,Fb];exact mul_neg_of_pos_of_neg (wp j ja) (div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx.2))
  obtain ⟨y,hy,dy⟩:=interval_mvt q D qc qD le_rfl ja.1 ja.2.le
  obtain ⟨z,hz,dz⟩:=interval_mvt q D qc qD ja.1.le ja.2 le_rfl
  have ny : D y<0 := by rw [dy,qa];exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ja.1)
  have pz : 0<D z := by rw [dz,qb];exact div_pos (by linarith) (sub_pos.mpr ja.2)
  exact (not_le_of_gt pz) (noRise y z hy.1 (hy.2.trans hz.1) hz.2 ny)

theorem no_origin_contact {b : ℝ} (F v q w D : ℝ→ℝ)
    (Fc:ContinuousOn F (Icc 0 b)) (qc:ContinuousOn q (Icc 0 b))
    (Fv : ∀ x∈Ioo 0 b, HasDerivAt F (v x) x)
    (qv : ∀ x∈Ioo 0 b, q x=w x*v x) (wp : ∀ x∈Ioo 0 b,0<w x)
    (qD : ∀ x∈Ioo 0 b, HasDerivAt q (D x) x) (qa:q 0=0)
    (Dneg:∀ x∈Ioo 0 b,D x<0) : StrictAntiOn F (Icc 0 b) := by
  intro x hx y hy hxy
  obtain ⟨i,hi,vi⟩:=interval_mvt F v Fc Fv hx.1 hxy hy.2
  have ia : i∈Ioo 0 b := ⟨hx.1.trans_lt hi.1,hi.2.trans_le hy.2⟩
  obtain ⟨j,hj,dj⟩:=interval_mvt q D qc qD le_rfl ia.1 ia.2.le
  have n:=Dneg j ⟨hj.1,hj.2.trans ia.2⟩
  rw [dj,qa,sub_zero] at n
  have ni : q i<0 := by apply lt_of_not_ge;intro hw;exact (not_le_of_gt n) (div_nonneg hw (sub_pos.mpr ia.1).le)
  rw [qv i ia] at ni
  have neg:=neg_of_mul_neg_right ni (wp i ia).le
  rw [vi] at neg
  apply lt_of_not_ge;intro hh
  exact (not_le_of_gt neg) (div_nonneg (sub_nonneg.mpr hh) (sub_pos.mpr hxy).le)
end RieszAnnulus
