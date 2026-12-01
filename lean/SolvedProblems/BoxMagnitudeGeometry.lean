module

public import SolvedProblems.BoxSliceEnergy
public import SolvedProblems.CubeMagnitudeFace

@[expose] public section
noncomputable section
namespace BoxSlice
open MeasureTheory BoxSobolev FirstMagnitude CubeMagnitude Set Real Finset Filter Topology
open scoped ContDiff

theorem magn_scaled {t : ℝ} (ht : 0<t) (S : Set V) :
    magnitude ((fun x : V=>t • x) '' S) 1=magnitude S t := by
  unfold magnitude
  congr 1
  ext r
  have d (x y : V) : dist (t • x) (t • y)=t*dist x y := by
    rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg ht.le]
  constructor
  · rintro (h|⟨n,q,w,hq,mass,pos,hr⟩)
    · exact Or.inl h
    choose p hp he using hq
    have e : energy (fun i j=>exp (-(1*dist (q i) (q j)))) w=energy (fun i j=>exp (-(t*dist (p i) (p j)))) w := by simp only [←he,d,one_mul]
    exact Or.inr ⟨n,p,w,hp,mass,e ▸ pos,e ▸ hr⟩
  · rintro (h|⟨n,p,w,hp,mass,pos,hr⟩)
    · exact Or.inl h
    exact Or.inr ⟨n,fun i=>t • p i,w,fun i=>⟨p i,hp i,rfl⟩,mass,by simpa only [d,one_mul] using pos,by simpa only [d,one_mul] using hr⟩

theorem image_box (a b : Axis→ℝ) {t : ℝ} (ht : 0<t) :
    (fun x : V=>t • x) '' box a b=box (fun k=>t*a k) (fun k=>t*b k) := by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩ k;exact ⟨mul_le_mul_of_nonneg_left (hy k).1 ht.le,mul_le_mul_of_nonneg_left (hy k).2 ht.le⟩
  · intro h
    refine ⟨t⁻¹ • x,fun k=>?_,by simp [smul_smul,ht.ne']⟩
    change a k≤t⁻¹*x k ∧ t⁻¹*x k≤b k
    rw [←div_eq_inv_mul]
    exact ⟨(le_div_iff₀ ht).mpr (by simpa [mul_comm] using (h k).1),(div_le_iff₀ ht).mpr (by simpa [mul_comm] using (h k).2)⟩

theorem volume_scale (a b : Axis→ℝ) (t : ℝ) :
    volumeTerm (fun k=>t*a k) (fun k=>t*b k)= t^5*volumeTerm a b := by
  simp [volumeTerm,←mul_sub,prod_mul_distrib]

theorem area_scale (a b : Axis→ℝ) (t : ℝ) (k : Axis) :
    area (fun r=>t*a r) (fun r=>t*b r) k= t^4*area a b k := by
  simp [area,←mul_sub,prod_mul_distrib]

theorem area_complement (a b : Axis→ℝ) (k : Axis) :
    (∏ m∈({k}:Finset Axis)ᶜ,(b m-a m))=area a b k := by
  classical
  let l:=fun j=>b j-a j
  have eq : ({k}:Finset Axis)ᶜ=Finset.univ.image k.succAbove := by
    ext i;simp [Fin.exists_succAbove_eq_iff]
  rw [eq,prod_image (fun _ _ _ _ e=>k.succAbove_right_injective e)]
  rfl

theorem recover_faces {a b : Axis→ℝ} (hab : ∀k,a k<b k) {M : ℝ}
    (h : ∀ δ>0,∃ u : V→ℝ, ContDiff ℝ ∞ u ∧ squareFinite u ∧
      (∀ x∈box (erodeLow a δ) (erodeHigh b δ),u x=1) ∧ physicalEnergy u≤M) :
    volumeTerm a b+6*(∑ k,area a b k)≤M := by
  let val (δ : ℝ):= volumeTerm (erodeLow a δ) (erodeHigh b δ)+6*∑ k,area (erodeLow a δ) (erodeHigh b δ) k
  have cont : Continuous val := by unfold val volumeTerm area erodeLow erodeHigh;fun_prop
  have lim : Tendsto val (𝓝[>] 0) (𝓝 (val 0)):=cont.continuousAt.continuousWithinAt
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0,∀k,erodeLow a δ k<erodeHigh b δ k := by
    apply eventually_all.mpr;intro k
    have h0: a k+0<b k-0 := by simpa using hab k
    exact ((continuous_const.add continuous_id).continuousAt.eventually_lt (continuous_const.sub continuous_id).continuousAt h0).filter_mono nhdsWithin_le_nhds
  have hb:val 0≤M := le_of_tendsto lim (by
    filter_upwards [pos,self_mem_nhdsWithin] with δ hwidth hd
    obtain ⟨u,sm,fin,eq,ub⟩:=h δ hd
    exact (physical_lower hwidth sm eq fin).trans ub)
  simpa [val,volumeTerm,area,erodeLow,erodeHigh] using hb

end BoxSlice
