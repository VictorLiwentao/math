module
public import SolvedProblems.MicroscopicFixedWeight
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
@[expose] public section
noncomputable section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Filter Real Finset
open scoped Topology RealInnerProductSpace FourierTransform SchwartzMap
variable {d : ℕ} {K : Set (V d)}
theorem mass_representative {d} {S : Set (V d)} (hs : Bornology.IsBounded S) :
    ∃ v : H d, interpolate feature S v := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs
  let b : ContDiffBump (0 : V d) := ⟨max r 1,max r 1+1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),by linarith⟩
  let g : SchwartzMap (V d) ℂ := (b.hasCompactSupport.comp_left (g:=Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f := 𝓕 g
  have h := schwartz_spectrum f
  refine ⟨h.toLp _,fun x hx => ?_⟩
  rw [vec_eval f.integrable h]
  have inv := g.continuous.fourierInv_fourier_eq g.integrable f.integrable
  rw [show 𝓕⁻ (f : V d→ℂ) x=g x from congrFun inv x]
  change b x=1
  exact b.one_of_mem_closedBall ((Metric.closedBall_subset_closedBall (le_max_left r 1)) (hr hx))

theorem scalar_limits (hc : IsCompact K) (hn : K.Nonempty) :
    Tendsto (FirstMagnitude.magnitude K) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => ((FirstMagnitude.magnitude K t)⁻¹-1)/t) (𝓝[>] 0) (𝓝 (-FirstMagnitude.maxEnergy K)) := by
  obtain ⟨C,hC⟩ := compact_energy_bound hc hn
  have H := FirstMagnitude.derivative_eq_energy hn hC
  have T : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have M : Tendsto (FirstMagnitude.magnitude K) (𝓝[>] 0) (𝓝 1) := by
    have h := (H.mul T).add_const 1
    simp only [mul_zero,zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    field_simp [ht.ne'] <;> ring
  refine ⟨M,?_⟩
  have h := H.neg.div M (by norm_num : (1:ℝ)≠0)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [M.eventually_ne (by norm_num : (1:ℝ)≠0),self_mem_nhdsWithin] with t ht (hp : 0<t)
  change -((FirstMagnitude.magnitude K t-1)/t)/(FirstMagnitude.magnitude K t)=((FirstMagnitude.magnitude K t)⁻¹-1)/t
  field_simp [ht,hp.ne'] <;> ring

theorem test_deficit_limit (hc : IsCompact K) (hn : K.Nonempty) (c : Atom K) (hm : mass K c=1) :
    Tendsto (fun t => (exponentialForm K t c c-(FirstMagnitude.magnitude K t)⁻¹)/t)
      (𝓝[>] 0) (𝓝 (FirstMagnitude.maxEnergy K-distanceForm K c c)) := by
  have f0 : exponentialForm K 0 c c=1 := by simp [exponential_zero,hm]
  have E := (exponential_derivative c).tendsto_slope_zero_right
  have D : Tendsto (fun t => (exponentialForm K t c c-1)/t) (𝓝[>] 0) (𝓝 (-(distanceForm K c c))) := by
    simpa [f0,div_eq_mul_inv,mul_comm] using E
  have L := D.sub (scalar_limits hc hn).2
  convert L using 1
  · funext t;ring
  · ring

/-- In fixed coordinates the actual transported weighting converges in the canonical
negative Sobolev norm. The same vector is the norm limit of every maximizing sequence. -/
theorem microscopic_weighting (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ u : H d, u∈fixedSupport K ∧ u∈closure (unitFields K 1) ∧
      (∀ v : H d,interpolate feature K v → inner ℝ v u=1) ∧
      (∀ t : ℝ,0<t→t≤1→∃! w : H d,isWeighting K t w) ∧
      (∀ c : ℕ→Atom K,(∀ n,mass K (c n)=1) →
        Tendsto (fun n=>distanceForm K (c n) (c n)) atTop (𝓝 (FirstMagnitude.maxEnergy K)) →
        Tendsto (fun n=>field K 1 (c n)) atTop (𝓝 u)) ∧
      (∀ W : ℝ→H d,(∀ t,0<t→t≤1→isWeighting K t (W t)) → Tendsto W (𝓝[>] 0) (𝓝 u)) := by
  obtain ⟨u,⟨mem,convergence⟩,_⟩ := maximizing_limit hc hn
  refine ⟨u,closure_support mem,mem,fun v hv=>closure_mass hv mem,?_,convergence,?_⟩
  · intro t ht hs
    obtain ⟨z,q,_,_,_,_,weight,_⟩ := positive_fixed_weight hc hn ht hs
    exact ⟨_,weight,fun w hw=>weighting_unique ht hs hw weight⟩
  · intro W w
    let L := 𝓝[>] (0:ℝ)
    let normalize (t : ℝ) := (FirstMagnitude.magnitude K t)⁻¹ • W t
    have normalized : Tendsto normalize L (𝓝 u) := by
      obtain ⟨c,mc,lc⟩ := maximizing_sequence hc hn
      have lu := convergence c mc lc
      apply Metric.tendsto_nhds.mpr
      intro ε ep
      have ea := (Metric.tendsto_nhds.mp lu) (ε/2) (half_pos ep)
      have eb := lc.eventually_const_lt (show FirstMagnitude.maxEnergy K-ε^2/8<FirstMagnitude.maxEnergy K by nlinarith [sq_pos_of_pos ep])
      obtain ⟨n,hna,hnb⟩ := (ea.and eb).exists
      have limit := test_deficit_limit hc hn (c n) (mc n)
      have B := limit.eventually_lt_const (show FirstMagnitude.maxEnergy K-distanceForm K (c n) (c n)<(ε/2)^2 by nlinarith [sq_pos_of_pos ep])
      filter_upwards [B,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t b (ht : 0<t) ht1
      obtain ⟨z,q,_,_,qp,eq,weight,deficit⟩ := positive_fixed_weight hc hn ht (le_of_lt ht1)
      have eqW := weighting_unique ht (le_of_lt ht1) (w t ht ht1.le) weight
      have mp : FirstMagnitude.magnitude K t ≠ 0 := eq ▸ inv_ne_zero qp.ne'
      have nz : normalize t=z := by simp [normalize,eqW,smul_smul,mp]
      have bb := (le_div_iff₀ ht).mpr (by simpa [mul_comm,eq] using deficit (c n) (mc n) :
        dist (field K 1 (c n)) z^2*t≤exponentialForm K t (c n) (c n)-(FirstMagnitude.magnitude K t)⁻¹)
      have close : dist z (field K 1 (c n))<ε/2 := by
        rw [dist_comm];exact (sq_lt_sq₀ dist_nonneg (half_pos ep).le).mp (bb.trans_lt b)
      rw [nz];exact (dist_triangle _ _ _).trans_lt (by linarith)
    have H := (scalar_limits hc hn).1.smul normalized
    simp only [one_smul] at H
    apply H.congr'
    filter_upwards [(scalar_limits hc hn).1.eventually_ne (by norm_num : (1:ℝ)≠0)] with t ht
    simp [normalize,smul_smul,ht]

end MicroscopicWeight
