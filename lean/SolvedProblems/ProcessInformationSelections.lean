module

public import SolvedProblems.ProcessInformationRowShape
public import SolvedProblems.ProcessInformationMarginalShape

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

theorem distinct_coords {A I : Type*} [MeasurableSpace A] [Fintype I]
    (μ : ℕ→Measure A) [∀i,IsProbabilityMeasure (μ i)] (g:I→ℕ) (inc:Function.Injective g) :
    MeasurePreserving (fun x : ℕ→A => fun i:I=>x (g i)) (Measure.infinitePi μ) (Measure.pi fun i:I=>μ (g i)) := by
  classical
  let S:=Finset.univ.image g
  let f:I→S:=fun i=>⟨g i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let e:I≃S:=Equiv.ofBijective f ⟨fun _ _ h=>inc (congrArg Subtype.val h),fun s=>by
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp s.2;exact ⟨i,Subtype.ext hi⟩⟩
  have E (t:S) : g (e.symm t)=t := congrArg Subtype.val (e.apply_symm_apply t)
  have R:=measurePreserving_piCongrLeft (fun i:I=>μ (g i)) e.symm
  simp_rw [E] at R
  have P:MeasurePreserving S.restrict (Measure.infinitePi μ) (Measure.pi fun i:S=>μ i) :=
    ⟨measurable_restrict _,Measure.infinitePi_map_restrict μ⟩
  convert R.comp P using 1
  funext x i;simp [Function.comp_def,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,Finset.restrict,e,f] <;> rfl

def uniformSeeds := Measure.infinitePi (fun _ : ℕ=>unitLaw)
instance : IsProbabilityMeasure uniformSeeds := by unfold uniformSeeds;infer_instance
def ys {j:ℕ} (m:ℕ) (g:Fin j→ℕ) (p:ℝ×(ℕ→ℝ)) := (p.1,fun i => safeWidth m p.1*p.2 (g i))
def Ylaw (m j:ℕ) := (latent.prod uniformSeeds).map (ys m (fun i:Fin j=>(i:ℕ)))
theorem ys_law {m j:ℕ} (g:Fin j→ℕ) (hg:Function.Injective g) :
    (latent.prod uniformSeeds).map (ys m g)=Ylaw m j := by
  let B:=fun p:ℝ×(Fin j→ℝ)=>(p.1,fun i=>safeWidth m p.1*p.2 i)
  have mB:Measurable B := by unfold B safeWidth;fun_prop
  have P:=(MeasurePreserving.id latent).prod (distinct_coords (fun _=>unitLaw) g hg)
  have Q:=(MeasurePreserving.id latent).prod (fin_coords (fun _=>unitLaw) j)
  have F:=congrArg (fun ν=>Measure.map B ν) (P.map_eq.trans Q.map_eq.symm)
  rw [Measure.map_map mB P.measurable,Measure.map_map mB Q.measurable] at F;exact F

theorem raw_probability_density (m j:ℕ) : Ylaw m j=densityMeasure (rawPdf m j) := by
  let V:=Measure.pi fun i:Fin 0=>noiseLaw m i
  have RV : rowLaw m j 0=(Ylaw m j).prod V := by
    have h1:MeasurePreserving (ys m (fun (i:Fin j)=>(i:ℕ))) (latent.prod uniformSeeds) (Ylaw m j) := ⟨by unfold ys safeWidth;fun_prop,rfl⟩
    exact (h1.prod (fin_coords (noiseLaw m) 0)).map_eq
  have h := congrArg (Measure.map (Prod.fst : Row j 0→_)) (row_density m j 0)
  rw [RV,measurePreserving_fst.map_eq] at h
  have f0 : (fun _ : Fin 0→ℝ=>(1:ℝ))=(fun p=>∏i:Fin 0,noisePdf m i (p i)) := by funext; simp
  have mV : V=densityMeasure (fun _ : Fin 0→ℝ=>1) := by
    rw [f0];dsimp [V];simp_rw [noise_density]
    letI (i:Fin 0) : IsProbabilityMeasure (densityMeasure (noisePdf m i)) := i.elim0
    exact dens_pi _ (fun i=>i.elim0) (fun i=>i.elim0) (fun i=>i.elim0)
  rw [h]
  have df : densityMeasure (rowPdf m j 0)=(densityMeasure (rawPdf m j)).prod V := by
    rw [mV];convert (dens_prod (A:=ℝ×(Fin j→ℝ)) (B:=Fin 0→ℝ) (raw_meas m j) (measurable_const (a:=(1:ℝ))) (raw_nn m j)).symm using 2
    funext p;simp [rowPdf]
  rw [df,measurePreserving_fst.map_eq]

theorem raw_shape {m j:ℕ} (hm:0<m) (hj:j≤m) : LogDensity (rawPdf m j) := by
  let f:ℝ×(Fin j→ℝ)→Row j 0:=fun p=>(p,0)
  have form (p) : rowPdf m j 0 (f p)=rawPdf m j p := by simp [rowPdf,f]
  have lc:=row_shape (l:=0) hm hj
  have line (x y) (a b:ℝ) : f (a • x+b • y)=a • f x + b • f y := by simp [f]
  constructor
  · intro x hx y hy a b ha hb hab
    have H:=lc.1 (x:=f x) (y:=f y) (by simpa [form] using hx) (by simpa [form] using hy) ha hb hab
    change 0<rowPdf m j 0 _ at H; rwa [←line,form] at H
  · intro x hx y hy a b ha hb hab
    have H:=lc.2 (x:=f x) (y:=f y) (by simpa [form] using hx) (by simpa [form] using hy) ha hb hab
    simpa [information,←line,form] using H

theorem raw_slice_integrable (m j:ℕ) (y:Fin j→ℝ) :
    Integrable (fun z=>rawPdf m j (z,y)) := by
  let C:ℝ:=(1/massOf latentWeight)*2^j
  have hC:0≤C:=by dsimp [C];positivity [weight_pos]
  have major: Integrable (trunc.indicator (fun _ :ℝ=>C)) :=
    (continuousOn_const.integrableOn_compact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))).integrable_indicator measurableSet_Icc
  apply major.mono' ((raw_meas m j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  filter_upwards with z
  change ‖rawPdf m j (z,y)‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (raw_nn m j (z,y))]
  by_cases hz:z∈trunc
  · rw [indicator_of_mem hz];unfold rawPdf
    have p : normalizedDensity latentWeight z≤1/massOf latentWeight := by
      simp only [normalizedDensity,latentWeight,indicator_of_mem hz];apply div_le_div_of_nonneg_right _ weight_pos.le;exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have u (i:Fin j) : uniformPdf (safeWidth m z) (y i)≤2 := by
      by_cases hy:y i∈Icc 0 (safeWidth m z)
      · simp [uniformPdf,hy];apply (inv_le_comm₀ (safe_pos ..) (by norm_num)).mpr;simpa [safeWidth,one_div] using (le_max_left (1/2:ℝ) (1+amp m*z))
      · simp [uniformPdf,hy]
    have nn (i:Fin j):0≤uniformPdf (safeWidth m z) (y i):=indicator_nonneg (fun _ _=>(inv_pos.mpr (safe_pos ..)).le) _
    exact mul_le_mul p (by simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>nn i) (fun i _=>u i))
      (Finset.prod_nonneg (fun i _=>nn i)) (by positivity [weight_pos])
  · simp [rawPdf,normalizedDensity,latentWeight,hz]
theorem raw_support (m j:ℕ) (z:ℝ) (y:Fin j→ℝ) (h:0<rawPdf m j (z,y)) : z∈trunc := by
  by_contra H;simp [rawPdf,normalizedDensity,latentWeight,H] at h

theorem hidden_shape {m j:ℕ} (hm:0<m) (hj:j≤m) :
    LogDensity (fun y:Fin j→ℝ=>∫z,rawPdf m j (z,y)) :=
  dropCoordinate (raw_nn m j) (raw_shape hm hj) (raw_slice_integrable m j) (raw_support m j)

end ProcessInformation
