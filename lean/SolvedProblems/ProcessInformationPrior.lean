module

public import SolvedProblems.ProcessInformationRatio
public import SolvedProblems.ProcessInformationEndpoint

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations InformationTransport
open scoped Topology ENNReal NNReal MeasureTheory

theorem size_grows : Tendsto blockSize atTop atTop := tendsto_atTop_mono (fun k=>by
  dsimp [blockSize];exact (start_ge k).trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 4≠0) (start k+1)))) tendsto_id

def centeredPast (k:ℕ) (p:Past k) := pastEnergy k p-∫z,pastEnergy k z ∂pastLaw k
def centeredLast (m:ℕ) (p:Row m m) := rowEnergy m m m p-∫z,rowEnergy m m m z ∂rowLaw m m m
def centeredEnd (k:ℕ) (p:Prefix k (blockSize k) (blockSize k)) := centeredPast k p.1+centeredLast (blockSize k) p.2
def endLaw (k:ℕ) := lawOf (prefixLaw k (blockSize k) (blockSize k)) (fun p=>stretch (blockSize k)*centeredEnd k p)
def endVar (k:ℕ) := variance (information (prefixPdf k (blockSize k) (blockSize k))) (prefixLaw k (blockSize k) (blockSize k))

theorem past_measE (k:ℕ) : Measurable (pastEnergy k) := Finset.measurable_sum _ fun i _=>(row_energy_meas ..).comp (measurable_pi_apply i)
theorem centeredPast_meas (k:ℕ) : Measurable (centeredPast k) := (past_measE _).sub_const _
theorem centeredLast_meas (m:ℕ) : Measurable (centeredLast m) := (row_energy_meas ..).sub_const _
theorem centeredEnd_meas (k:ℕ) : Measurable (centeredEnd k) := ((centeredPast_meas k).comp measurable_fst).add ((centeredLast_meas _).comp measurable_snd)

theorem past_root (k:ℕ) : sqrt (variance (pastEnergy k) (pastLaw k)) ≤ 4*((start k:ℝ)+1) := by
  apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
  have E:=(abs_le.mp (past_error k)).2
  have a : (k:ℝ)≤start k := by exact_mod_cast start_ge k
  have root:sqrt (start k:ℝ)≤(start k:ℝ)+1 := (sqrt_le_iff).mpr ⟨by positivity,by nlinarith [sq_nonneg (start k:ℝ)]⟩
  have B:=mul_le_mul_of_nonneg_left root (show 0≤(k:ℝ) by positivity)
  have C:=mul_le_mul_of_nonneg_right a (show 0≤(start k:ℝ)+1 by positivity)
  nlinarith [sq_nonneg (start k:ℝ)]

theorem sqrt_size (k:ℕ) : sqrt (blockSize k:ℝ)=((start k:ℝ)+1)^2 := by
  dsimp [blockSize];push_cast;rw [show ((start k:ℝ)+1)^4=(((start k:ℝ)+1)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

theorem prior_gap (k:ℕ) {f : ℝ→ℝ} {L : ℝ≥0} (lip:LipschitzWith L f) {C:ℝ} (cap:∀x y,dist (f x) (f y)≤C) :
    |(∫z,f z ∂(rowScaled (blockSize k):Measure ℝ))-(∫z,f z ∂(endLaw k:Measure ℝ))|
      ≤(L:ℝ)*(4*sqrt 2)/((start k:ℝ)+1) := by
  let m:=blockSize k
  let μ:=prefixLaw k m m
  let a:=stretch m
  let x := fun p:Prefix k m m=>centeredLast m p.2
  let y := centeredEnd k
  have hm:=size_pos k
  have mx:Measurable x := (centeredLast_meas m).comp measurable_snd
  have my:Measurable y := centeredEnd_meas k
  have sub (p) : y p-x p=centeredPast k p.1 := by dsimp [y,x,centeredEnd];ring
  have lp:MemLp (centeredPast k) 2 (pastLaw k) := (past_lp k).sub (memLp_const _)
  have cost : Integrable (fun p=>(y p-x p)^2) μ := by simp_rw [sub];exact (lp.comp_fst _).integrable_sq
  have eg := integral_gap (m:=μ) lip cap a (stretch_pos hm).le mx my cost
  have amount : (∫p,(y p-x p)^2 ∂μ)=variance (pastEnergy k) (pastLaw k) := by
    simp_rw [sub];change (∫p:Prefix k m m,(centeredPast k p.1)^2 ∂(pastLaw k).prod (rowLaw m m m))=_
    rw [integral_fun_fst (fun u=>(centeredPast k u)^2),variance_eq_integral (past_measE k).aemeasurable];simp [centeredPast]
  rw [amount] at eg
  have fM : Measurable f := lip.continuous.measurable
  have re : (∫z,f z ∂(rowScaled m:Measure ℝ))=∫p,f (a*x p) ∂μ := by
    change (∫z,f z ∂(rowLaw m m m).map (fun q=>a*centeredLast m q)) = _
    have ma : Measurable (fun q=>a*centeredLast m q) := measurable_const.mul (centeredLast_meas m)
    rw [integral_map ma.aemeasurable fM.aestronglyMeasurable]
    symm;exact push_integral (measurePreserving_snd (μ:=pastLaw k) (ν:=rowLaw m m m)) (fM.comp (measurable_const.mul (centeredLast_meas m)))
  have en : (∫z,f z ∂(endLaw k:Measure ℝ))=∫p,f (a*y p) ∂μ :=
    integral_map (measurable_const.mul my).aemeasurable fM.aestronglyMeasurable
  change |(∫z,f z ∂(rowScaled m:Measure ℝ))-(∫z,f z ∂(endLaw k:Measure ℝ))|≤_
  rw [re,en]
  apply eg.trans
  calc
    _≤L*a*(4*((start k:ℝ)+1)) := mul_le_mul_of_nonneg_left (past_root k) (mul_nonneg L.coe_nonneg (stretch_pos hm).le)
    _=_ := by dsimp [a,m,stretch];rw [sqrt_size];field_simp <;> ring

theorem end_CLT : Tendsto endLaw atTop (𝓝 limitLaw) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,cap⟩ ⟨L,lip⟩
  have last:=tendsto_iff_forall_lipschitz_integral_tendsto.mp (row_clt.comp size_grows) f ⟨C,cap⟩ ⟨L,lip⟩
  have vanish : Tendsto (fun k=>(L:ℝ)*(4*sqrt 2)/((start k:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp start_unbounded).const_mul ((L:ℝ)*(4*sqrt 2))
  have error : Tendsto (fun k=>(∫z,f z ∂(rowScaled (blockSize k):Measure ℝ))-(∫z,f z ∂(endLaw k:Measure ℝ))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k=>by simpa [Real.norm_eq_abs] using prior_gap k lip cap) vanish
  simpa [Function.comp_def] using last.sub error

theorem endpoint_variance_ratio : Tendsto (fun k=>endVar k/blockSize k) atTop (𝓝 (1/2)) := by
  let C (k:ℕ):ℝ:=coords k (blockSize k) (blockSize k)
  have p (k) : 0<C k := by dsimp [C,coords];positivity
  have conv : Tendsto (fun k=>endVar k/C k) atTop (𝓝 (1/4)) := by
    apply Metric.tendsto_nhds.mpr;intro ε he
    obtain ⟨N,hN⟩:=variance_quarter ε he
    filter_upwards [start_unbounded.eventually_ge_atTop N] with k hk
    exact hN k _ _ le_rfl le_rfl (by omega) (le_trans hk (by unfold coords;omega))
  have grow : Tendsto (fun k=>(1:ℝ)/blockSize k) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp size_grows
  have pos (k):0<(blockSize k:ℝ) := by exact_mod_cast size_pos k
  have clock : Tendsto (fun k=>C k/blockSize k) atTop (𝓝 2) := by
    have H := (prev_negligible.add grow).add (tendsto_const_nhds (x:=(2:ℝ)))
    have H' : Tendsto (fun k=>(start k:ℝ)/blockSize k+1/blockSize k+2) atTop (𝓝 2) := by simpa using H
    apply H'.congr';filter_upwards with k
    dsimp [C,coords];push_cast;field_simp [(pos k).ne'];ring
  have H:=conv.mul clock
  convert H using 1
  · funext k;field_simp [(p k).ne']
  · norm_num

end ProcessInformation
