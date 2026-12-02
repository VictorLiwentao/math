module

public import SolvedProblems.ProcessInformationSelections

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def DensityLaw {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasureSpace E] (μ:Measure E) : Prop :=
  ∃f:E→ℝ,Measurable f ∧ (∀x,0≤f x) ∧ μ=densityMeasure f ∧ LogDensity f

theorem good_prod {A B:Type*} [AddCommMonoid A] [Module ℝ A] [MeasureSpace A] [SFinite (volume:Measure A)]
    [AddCommMonoid B] [Module ℝ B] [MeasureSpace B] [SFinite (volume:Measure B)] {μ:Measure A} {ν:Measure B}
    (a:DensityLaw μ) (b:DensityLaw ν) : DensityLaw (μ.prod ν) := by
  obtain ⟨f,mf,nf,rfl,lf⟩:=a;obtain ⟨g,mg,ng,rfl,lg⟩:=b
  exact ⟨_,(mf.comp measurable_fst).mul (mg.comp measurable_snd),fun p=>mul_nonneg (nf p.1) (ng p.2),
    dens_prod mf mg nf,logDensity_prod nf ng lf lg⟩

theorem good_pi {I:Type*} [Fintype I] {A:I→Type*} [∀i,AddCommMonoid (A i)] [∀i,Module ℝ (A i)] [∀i,MeasureSpace (A i)]
    [∀i,SigmaFinite (volume:Measure (A i))] (μ:∀i,Measure (A i)) [∀i,IsProbabilityMeasure (μ i)] (qs:∀i,DensityLaw (μ i)) :
    DensityLaw (Measure.pi μ) := by
  choose f mf nf eq lf using qs
  letI (i:I) : IsProbabilityMeasure (densityMeasure (f i)) := eq i ▸ (inferInstance : IsProbabilityMeasure (μ i))
  refine ⟨fun p=>∏i,f i (p i),Finset.measurable_prod _ (fun i _=>(mf i).comp (measurable_pi_apply i)),fun _=>Finset.prod_nonneg (fun i _=>nf i _),?_,logDensity_pi f nf lf⟩
  rw [show μ=(fun i=>densityMeasure (f i)) from funext eq];exact dens_pi f mf nf (fun i=>dens_integrable (mf i) (nf i))

theorem noise_good (m i:ℕ) : DensityLaw (noiseLaw m i) := by
  refine ⟨noisePdf m i,noise_meas ..,noise_nn m i,noise_density ..,?_⟩
  have eq : {w|0<noisePdf m i w}=noiseSet m i := Set.ext (noise_pos_iff m i)
  have cv : Convex ℝ (noiseSet m i) := by unfold noiseSet;split <;> first | exact convex_Ioi _ | exact convex_Icc _ _
  unfold LogDensity;rw [eq]
  refine ⟨cv,?_⟩;intro x hx y hy a b ha hb hab
  have G (z:ℝ) (hz:z∈noiseSet m i) : information (noisePdf m i) z=noiseEnergy m i z := by simp [information,noise_on hz]
  rw [G _ (cv hx hy ha hb hab),G _ hx,G _ hy];by_cases h:active m i <;> simp [noiseEnergy,h]

private theorem slice_lint {A : Type*} [MeasureSpace A] {p : A→ℝ} (mp : Measurable p) {g:A→ℝ≥0∞} (mg:Measurable g) :
    (∫⁻x,g x ∂densityMeasure p)=∫⁻x,ENNReal.ofReal (p x)*g x :=
  lintegral_withDensity_eq_lintegral_mul _ mp.ennreal_ofReal mg

theorem drop_density {A : Type*} [MeasureSpace A] [SigmaFinite (volume:Measure A)] {p:ℝ×A→ℝ}
    (mp:Measurable p) (nn:∀x,0≤p x) (int:∀y,Integrable (fun z=>p (z,y))) :
    (densityMeasure p).map Prod.snd = densityMeasure (fun y=>∫z,p (z,y)) := by
  apply Measure.ext_of_lintegral;intro φ mφ
  have mg : Measurable (fun y=>∫z,p (z,y)) := mp.stronglyMeasurable.integral_prod_left'.measurable
  rw [lintegral_map mφ measurable_snd, slice_lint mp (g:=fun x=>φ x.2) (mφ.comp measurable_snd)]
  change (∫⁻ x,ENNReal.ofReal (p x)*φ x.2 ∂(volume:Measure ℝ).prod volume) = _
  have mx : Measurable (fun x:ℝ×A=>ENNReal.ofReal (p x)*φ x.2) := mp.ennreal_ofReal.mul (mφ.comp measurable_snd)
  rw [lintegral_prod_symm _ mx.aemeasurable,
    slice_lint mg mφ]
  apply lintegral_congr;intro y
  rw [ofReal_integral_eq_lintegral_ofReal (int y) (ae_of_all _ (fun z=>nn (z,y)))]
  exact lintegral_mul_const (φ y) (f:=fun x:ℝ=>ENNReal.ofReal (p (x,y))) (mp.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal

structure Pick (m : ℕ) where
  ny : ℕ
  nw : ℕ
  ys : Fin ny ↪ Fin m
  ws : Fin nw ↪ Fin m

def Pick.visible {m} (s:Pick m) (p:Row m m) : Row s.ny s.nw := ((p.1.1,fun i=>p.1.2 (s.ys i)),fun i=>p.2 (s.ws i))
def Pick.hidden {m} (s:Pick m) (p:Row m m) : (Fin s.ny→ℝ)×(Fin s.nw→ℝ) := ((s.visible p).1.2,(s.visible p).2)

def maskedNoise {m} (s:Pick m) := Measure.pi (fun i:Fin s.nw=>noiseLaw m (s.ws i))
instance {m} (s:Pick m) : IsProbabilityMeasure (maskedNoise s) := by unfold maskedNoise;infer_instance

theorem visible_law {m} (s:Pick m) : (rowLaw m m m).map s.visible=(Ylaw m s.ny).prod (maskedNoise s) := by
  let g:=fun i:Fin s.ny=>(s.ys i:ℕ)
  let h:=fun i:Fin s.nw=>(s.ws i:ℕ)
  have yM : MeasurePreserving (ys m g) (latent.prod uniformSeeds) (Ylaw m s.ny) :=
    ⟨by unfold ys safeWidth;fun_prop,ys_law g (Fin.val_injective.comp s.ys.injective)⟩
  have wM:=distinct_coords (noiseLaw m) h (Fin.val_injective.comp s.ws.injective)
  rw [rowLaw,Measure.map_map (by unfold Pick.visible;fun_prop) (draw_meas ..)]
  exact (yM.prod wM).map_eq

theorem visible_good {m} (hm:0<m) (s:Pick m) : DensityLaw ((rowLaw m m m).map s.visible) := by
  rw [visible_law];apply good_prod _ (good_pi _ (fun i:Fin s.nw=>noise_good m (s.ws i)))
  exact ⟨_,raw_meas ..,raw_nn m _,raw_probability_density m _,raw_shape hm (by simpa using Fintype.card_le_of_injective s.ys s.ys.injective)⟩

theorem hidden_good {m} (hm:0<m) (s:Pick m) : DensityLaw ((rowLaw m m m).map s.hidden) := by
  have M:Measurable s.visible := by unfold Pick.visible;fun_prop
  have path : (rowLaw m m m).map s.hidden=((Ylaw m s.ny).map Prod.snd).prod (maskedNoise s) := by
    conv_rhs => rw [←(MeasurePreserving.id (maskedNoise s)).map_eq,Measure.map_prod_map _ _ measurable_snd measurable_id,
      ←visible_law,Measure.map_map (measurable_snd.prodMap measurable_id) M]
    rfl
  rw [path];apply good_prod _ (good_pi _ (fun i:Fin s.nw=>noise_good m (s.ws i)))
  rw [raw_probability_density,drop_density (raw_meas m s.ny) (raw_nn m s.ny) (raw_slice_integrable m s.ny)]
  exact ⟨_,(raw_meas m s.ny).stronglyMeasurable.integral_prod_left'.measurable,
    fun y=>integral_nonneg fun z=>raw_nn ..,rfl,hidden_shape hm (by simpa using Fintype.card_le_of_injective s.ys s.ys.injective)⟩

end ProcessInformation
