module

public import SolvedProblems.BallRadialCusp

@[expose] public section
noncomputable section
namespace SharpBallBody
open Real Filter
open scoped Topology
theorem cusp_exponent {β p : ℝ} (b : 0<β) (h : 0<p) (hp : β-1<p) :
    ∃ γ : ℝ,0<γ ∧ p-β≤γ ∧ 0<1+p-β+γ*(-(1/p)-1) := by
  let d := 1+1/p
  have dp : 0<d := by dsimp [d];positivity
  have v : max 0 (p-β)<(1+p-β)/d := by
    apply (lt_div_iff₀ dp).mpr
    rcases le_total (p-β) 0 with l|l
    · rw [max_eq_left l,zero_mul];linarith
    · rw [max_eq_right l]
      dsimp [d]
      field_simp
      nlinarith
  obtain ⟨γ,lo,hi⟩ := exists_between v
  refine ⟨γ,(le_max_left ..).trans_lt lo,((le_max_right ..).trans_lt lo).le,?_⟩
  have hg := (lt_div_iff₀ dp).mp hi
  dsimp [d] at hg
  linarith only [hg]

theorem cusp_growth_lower {β p γ R : ℝ} (b : 0<β) (p1 : 1≤p) (g : 0<γ) (pq : p-β≤γ) (r : 1≤R) :
    let q := -(1/p)
    let C := p*(1+2^γ/γ)
    let K := (-q)*(p*3^(-β))*C^(q-1)
    K*R^(1+p-β+γ*(q-1))≤R*(value β p R-value β p (2*R)) := by
  let q := -(1/p)
  let C := p*(1+2^γ/γ)
  have h : 0<p := zero_lt_one.trans_le p1
  have rp : 0<R := zero_lt_one.trans_le r
  have qp : q<0 := neg_lt_zero.mpr (one_div_pos.mpr h)
  have cp : 0<C := by dsimp [C];positivity
  have xp := moment_pos (β:=β) p1 rp
  have yl := moment_growth b.le p1 r
  have yu := moment_upper b.le p1 g pq r
  have pos : 0<p*3^(-β)*R^(p-β) := by positivity
  have xy : moment β p R<moment β p (2*R) := by linarith only [yl,pos]
  have way := inverse_tangent (q:=q) qp xp xy
  have rpn : 0≤R^(p-β) := (Real.rpow_pos_of_pos rp _).le
  have mlow : (C*R^γ)^(q-1)≤(moment β p (2*R))^(q-1) :=
    Real.rpow_le_rpow_of_nonpos (xp.trans xy) yu (by linarith)
  have mul := mul_le_mul yl mlow (Real.rpow_nonneg (by positivity : 0≤C*R^γ) _) (sub_nonneg.mpr xy.le)
  have id : R*(p*3^(-β)*R^(p-β)*(C*R^γ)^(q-1)) =
      (p*3^(-β))*C^(q-1)*R^(1+p-β+γ*(q-1)) := by
    rw [Real.mul_rpow cp.le (Real.rpow_nonneg rp.le _),←Real.rpow_mul rp.le]
    calc _ = (p*3^(-β))*C^(q-1)*(R^(1:ℝ)*R^(p-β)*R^(γ*(q-1))) := by rw [Real.rpow_one];ring
         _ = _ := by rw [←Real.rpow_add rp,←Real.rpow_add rp];ring_nf
  change (-q)*(p*3^(-β))*C^(q-1)*R^(1+p-β+γ*(q-1))≤R*((moment β p R)^q-(moment β p (2*R))^q)
  calc _ = (-q)*(R*(p*3^(-β)*R^(p-β)*(C*R^γ)^(q-1))) := by rw [id];ring
       _ ≤ R*((-q)*(moment β p (2*R)-moment β p R)*(moment β p (2*R))^(q-1)) := by
         calc _ ≤ (-q)*(R*((moment β p (2*R)-moment β p R)*(moment β p (2*R))^(q-1))) :=
                     mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mul rp.le) (neg_nonneg.mpr qp.le)
              _ = _ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left way rp.le

/-- A single cutoff witnesses a strict oblique triangle violation for every
exponent above the claimed sharp range, including the critical moment p=β. -/
theorem tilt_exists {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ R : ℝ,1≤R ∧ value β p (2*R)+1/R<value β p R := by
  have p1 : 1≤p := by linarith
  have bp : 0<β := by linarith
  have pp : 0<p := by linarith
  obtain ⟨γ,g,pq,ee⟩ := cusp_exponent bp pp hp
  let q := -(1/p)
  let C := p*(1+2^γ/γ)
  let K := (-q)*(p*3^(-β))*C^(q-1)
  let e := 1+p-β+γ*(q-1)
  have kp : 0<K := by dsimp [K,C,q];rw [neg_neg];positivity
  have tv : Tendsto (fun x:ℝ => x^e) atTop atTop := tendsto_rpow_atTop ee
  have large := (tendsto_atTop.1 tv) (2/K)
  obtain ⟨R,r,he⟩ := (large.and (eventually_ge_atTop (1:ℝ))).exists
  have rp : 0<R := zero_lt_one.trans_le he
  have growth := cusp_growth_lower bp p1 g pq he
  change K*R^e≤R*(value β p R-value β p (2*R)) at growth
  have rr := (div_le_iff₀ kp).mp r
  refine ⟨R,he,?_⟩
  apply (lt_sub_iff_add_lt').mp
  apply (div_lt_iff₀ rp).mpr
  nlinarith only [rr,growth]
end SharpBallBody
