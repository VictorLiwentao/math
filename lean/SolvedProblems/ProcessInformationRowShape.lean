module

public import SolvedProblems.ProcessInformationRows
public import SolvedProblems.ProcessInformationTensor

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def noiseSet (m i : ℕ) := if active m i then Ioi (0:ℝ) else Icc (0:ℝ) 1
def noiseEnergy (m i : ℕ) (w : ℝ) := if active m i then w else 0
def noiseSum (m : ℕ) {l : ℕ} (w : Fin l→ℝ) := ∑i:Fin l,noiseEnergy m i (w i)
def rowEnergy (m j l : ℕ) (p : Row j l) := energy m j p.1.1+noiseSum m p.2
def rowSupport (m j l : ℕ) : Set (Row j l) :=
  {p | p.1.1∈trunc ∧ (∀i, p.1.2 i∈Icc 0 (1+amp m*p.1.1)) ∧ ∀i:Fin l,p.2 i∈noiseSet m i}

theorem noise_pos_iff (m i : ℕ) (w : ℝ) : 0<noisePdf m i w ↔ w∈noiseSet m i := by
  by_cases a:active m i <;> by_cases pos:0<w <;> by_cases h:w∈Icc (0:ℝ) 1 <;> simp [noisePdf,expPdf,unitPdf,noiseSet,a,h,pos,exp_pos]
theorem noise_on {m i : ℕ} {w : ℝ} (h : w∈noiseSet m i) : noisePdf m i w=exp (-noiseEnergy m i w) := by
  by_cases a:active m i <;> simp [noiseSet,a] at h <;> simp [noisePdf,expPdf,unitPdf,noiseEnergy,a,h]

theorem row_nn (m j l : ℕ) (p : Row j l) : 0≤rowPdf m j l p :=
  mul_nonneg (raw_nn ..) (Finset.prod_nonneg fun _ _=>noise_nn ..)

theorem row_pos {m j l : ℕ} (hm : 0<m) (p : Row j l) :
    0<rowPdf m j l p ↔ p∈rowSupport m j l := by
  let z := p.1.1
  have hn : 0≤normalizedDensity latentWeight z := div_nonneg (weight_nonneg _) weight_pos.le
  have un (i : Fin j) : 0≤uniformPdf (safeWidth m z) (p.1.2 i) := indicator_nonneg (fun _ _=>(inv_pos.mpr (safe_pos ..)).le) _
  have lp : 0<normalizedDensity latentWeight z ↔ z∈trunc := by
    rw [normalizedDensity,div_pos_iff_of_pos_right weight_pos];by_cases h:z∈trunc <;> simp [latentWeight,h,exp_pos]
  have up (i:Fin j) : 0<uniformPdf (safeWidth m z) (p.1.2 i) ↔ p.1.2 i∈Icc 0 (safeWidth m z) := by
    by_cases h:p.1.2 i∈Icc 0 (safeWidth m z) <;> simp [uniformPdf,h,safe_pos]
  change 0<(normalizedDensity latentWeight z * ∏i:Fin j,uniformPdf (safeWidth m z) (p.1.2 i))*(∏i:Fin l,noisePdf m i (p.2 i)) ↔ _
  rw [pos_mul (mul_nonneg hn (Finset.prod_nonneg fun i _=>un i)) (Finset.prod_nonneg (fun i _=>noise_nn ..)),
    pos_mul hn (Finset.prod_nonneg fun i _=>un i), pos_prod (fun i _=>un i),
    pos_prod (fun i _=>noise_nn ..),lp]
  simp only [Finset.mem_univ,forall_const,up,noise_pos_iff]
  change ((_ ∧ _) ∧ _) ↔ z∈trunc ∧ _ ∧ _
  constructor
  · rintro ⟨⟨hz,ys⟩,ws⟩;exact ⟨hz,by simpa [width_eq hm hz] using ys,ws⟩
  · rintro ⟨hz,ys,ws⟩;exact ⟨⟨hz,by simpa [width_eq hm hz] using ys⟩,ws⟩

theorem row_info_at {m j l : ℕ} (hm : 0<m) {p : Row j l} (hp : p∈rowSupport m j l) :
    information (rowPdf m j l) p = rowEnergy m j l p + log (massOf latentWeight) := by
  obtain ⟨hz,hy,hw⟩ := hp
  have P := width_pos hm hz
  have up (i:Fin j) : uniformPdf (safeWidth m p.1.1) (p.1.2 i)=(1+amp m*p.1.1)⁻¹ := by simp [uniformPdf,width_eq hm hz,hy i]
  have ep := Finset.prod_pos (s:=Finset.univ) (fun (i:Fin l) _=> (noise_pos_iff m i _).mpr (hw i))
  simp only [information,rowPdf,rawPdf,up,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    normalizedDensity,latentWeight,indicator_of_mem hz]
  rw [Real.log_mul (mul_pos (div_pos (exp_pos _) weight_pos) (pow_pos (inv_pos.mpr P) _)).ne' ep.ne',
    Real.log_mul (div_pos (exp_pos _) weight_pos).ne' (pow_pos (inv_pos.mpr P) _).ne',
    Real.log_div (exp_pos _).ne' weight_pos.ne',Real.log_exp,Real.log_pow,Real.log_inv,
    Real.log_prod (fun (i:Fin l) _=>((noise_pos_iff ..).mpr (hw i)).ne')]
  simp_rw [noise_on (hw _),Real.log_exp,Finset.sum_neg_distrib];unfold rowEnergy energy stepLog noiseSum;ring

theorem row_shape {m j l : ℕ} (hm : 0<m) (hj : j≤m) :
    ConvexOn ℝ {p | 0<rowPdf m j l p} (information (rowPdf m j l)) := by
  have S : {p | 0<rowPdf m j l p}=rowSupport m j l := Set.ext (row_pos hm)
  rw [S]
  have sc : Convex ℝ (rowSupport m j l) := by
    intro x hx y hy a b ha hb hab
    obtain ⟨xz,xy,xw⟩:=hx;obtain ⟨yz,yy,yw⟩:=hy
    refine ⟨(convex_Icc _ _) xz yz ha hb hab,fun i=>?_,fun i=>?_⟩
    · change 0≤a*x.1.2 i+b*y.1.2 i ∧ a*x.1.2 i+b*y.1.2 i≤1+amp m*(a*x.1.1+b*y.1.1)
      obtain ⟨x0,x1⟩:=xy i;obtain ⟨y0,y1⟩:=yy i
      refine ⟨by positivity,?_⟩
      nlinarith [mul_le_mul_of_nonneg_left x1 ha,mul_le_mul_of_nonneg_left y1 hb]
    · have cv : Convex ℝ (noiseSet m i) := by unfold noiseSet;split <;> first | exact convex_Ioi _ | exact convex_Icc _ _
      exact cv (xw i) (yw i) ha hb hab
  refine ⟨sc,?_⟩
  intro x hx y hy a b ha hb hab
  rw [row_info_at hm (sc hx hy ha hb hab),row_info_at hm hx,row_info_at hm hy]
  have c := (energy_convex hm hj).2 hx.1 hy.1 ha hb hab
  have eq : noiseSum m (a • x.2+b • y.2)=a*noiseSum m x.2+b*noiseSum m y.2 := by
    unfold noiseSum;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;by_cases h:active m i <;> simp [noiseEnergy,h,Pi.smul_apply,smul_eq_mul]
  change energy m j (a*x.1.1+b*y.1.1)+noiseSum m (a • x.2+b • y.2)+_≤a*(_+_)+b*(_+_)
  rw [eq];dsimp [rowEnergy];change energy m j (a*x.1.1+b*y.1.1)≤a*energy m j x.1.1+b*energy m j y.1.1 at c
  nlinarith [congrArg (fun t : ℝ => t*log (massOf latentWeight)) hab]

theorem row_info_ae {m j l : ℕ} (hm:0<m) :
    ∀ᵐ p ∂rowLaw m j l, information (rowPdf m j l) p = rowEnergy m j l p + log (massOf latentWeight) := by
  rw [row_density];apply (ae_withDensity_iff (f:=fun p=>ENNReal.ofReal (rowPdf m j l p)) (row_meas ..).ennreal_ofReal).mpr
  filter_upwards with p h;apply row_info_at hm ((row_pos hm p).mp (ENNReal.ofReal_ne_zero_iff.mp h))

end ProcessInformation
