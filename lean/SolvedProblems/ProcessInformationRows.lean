module

public import SolvedProblems.ProcessInformationDensities
public import SolvedProblems.ProcessInformationProducts
public import SolvedProblems.ProcessInformationSchedule

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def noiseLaw (m i : ℕ) : Measure ℝ := if active m i then expLaw else unitLaw
instance (m i : ℕ) : IsProbabilityMeasure (noiseLaw m i) := by unfold noiseLaw;split <;> infer_instance
def noisePdf (m i : ℕ) : ℝ→ℝ := if active m i then expPdf else unitPdf
theorem noise_meas (m i : ℕ) : Measurable (noisePdf m i) := by unfold noisePdf;split <;> first | exact exp_meas | exact unit_meas
theorem noise_nn (m i : ℕ) (x : ℝ) : 0≤noisePdf m i x := by
  unfold noisePdf;split
  · exact indicator_nonneg (fun _ _=>(exp_pos _).le) x
  · exact unit_nn x
theorem noise_density (m i : ℕ) : noiseLaw m i=densityMeasure (noisePdf m i) := by
  by_cases h:active m i <;> simp [h,noiseLaw,noisePdf,exp_density,unitLaw]

abbrev Row (j l : ℕ) := (ℝ × (Fin j→ℝ)) × (Fin l→ℝ)
abbrev Seeds := (ℝ × (ℕ→ℝ)) × (ℕ→ℝ)
def seeds (m : ℕ) : Measure Seeds :=
  (latent.prod (Measure.infinitePi (fun _ : ℕ=>unitLaw))).prod (Measure.infinitePi (noiseLaw m))
instance (m : ℕ) : IsProbabilityMeasure (seeds m) := by unfold seeds;infer_instance

def draw (m j l : ℕ) (o : Seeds) : Row j l :=
  ((o.1.1,fun i=>safeWidth m o.1.1*o.1.2 i),fun i=>o.2 i)
theorem draw_meas (m j l : ℕ) : Measurable (draw m j l) := by unfold draw safeWidth;fun_prop

def rowLaw (m j l : ℕ) := (seeds m).map (draw m j l)
instance (m j l : ℕ) : IsProbabilityMeasure (rowLaw m j l) :=
  (Measure.isProbabilityMeasure_map_iff (draw_meas m j l).aemeasurable).mpr inferInstance

def trim {m j l : ℕ} (hj : j≤m) (hl : l≤m) (r : Row m m) : Row j l :=
  ((r.1.1,fun i=>r.1.2 (Fin.castLE hj i)),fun i=>r.2 (Fin.castLE hl i))
theorem trim_preserves {m j l : ℕ} (hj : j≤m) (hl : l≤m) :
    MeasurePreserving (trim hj hl) (rowLaw m m m) (rowLaw m j l) := by
  have h : Measurable (trim hj hl) := by unfold trim;fun_prop
  exact ⟨h,by rw [rowLaw,Measure.map_map h (draw_meas ..)];rfl⟩

def rawPdf (m j : ℕ) (p : ℝ×(Fin j→ℝ)) :=
  normalizedDensity latentWeight p.1 * ∏i:Fin j,uniformPdf (safeWidth m p.1) (p.2 i)
def rowPdf (m j l : ℕ) (p : Row j l) := rawPdf m j p.1 * ∏i:Fin l,noisePdf m i (p.2 i)

theorem uniform_meas : Measurable (fun x : ℝ×ℝ=>uniformPdf x.1 x.2) := by
  let S : Set (ℝ×ℝ) := {x|0≤x.2 ∧ x.2≤x.1}
  have h : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  convert (measurable_fst.inv.indicator h) using 1
  funext x;by_cases hx:x∈S <;> simp only [S,mem_setOf_eq] at hx <;> simp [uniformPdf,S,hx]

theorem raw_meas (m j : ℕ) : Measurable (rawPdf m j) := by
  apply ((weight_meas.div_const _).comp measurable_fst).mul
  apply Finset.measurable_prod;intro i _
  exact uniform_meas.comp ((by dsimp [safeWidth];fun_prop : Measurable (fun p : ℝ×(Fin j→ℝ)=>safeWidth m p.1)).prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem raw_nn (m j : ℕ) (x : ℝ×(Fin j→ℝ)) : 0≤rawPdf m j x :=
  mul_nonneg (div_nonneg (weight_nonneg _) weight_pos.le)
    (Finset.prod_nonneg fun i _=>indicator_nonneg (fun _ _=>(inv_pos.mpr (safe_pos ..)).le) _)

theorem row_meas (m j l : ℕ) : Measurable (rowPdf m j l) := by
  apply ((raw_meas m j).comp measurable_fst).mul
  exact Finset.measurable_prod _ fun i _=>(noise_meas m i).comp ((measurable_pi_apply i).comp measurable_snd)

theorem row_density (m j l : ℕ) : rowLaw m j l = densityMeasure (rowPdf m j l) := by
  let U : Measure (Fin j→ℝ) := Measure.pi fun _=>unitLaw
  let W : Measure (Fin l→ℝ) := Measure.pi fun i=>noiseLaw m i
  let F := fun p : ℝ×(Fin j→ℝ)=> (p.1,fun i => safeWidth m p.1*p.2 i)
  have fM : Measurable F := by unfold F safeWidth;fun_prop
  have projection : MeasurePreserving (fun o : Seeds => ((o.1.1,fun i:Fin j=>o.1.2 i),fun i:Fin l=>o.2 i))
      (seeds m) ((latent.prod U).prod W) :=
    ((MeasurePreserving.id latent).prod (fin_coords (fun _=>unitLaw) j)).prod (fin_coords (noiseLaw m) l)
  have fact : rowLaw m j l=((latent.prod U).map F).prod W := by
    conv_rhs => rw [←(MeasurePreserving.id W).map_eq,Measure.map_prod_map _ _ fM measurable_id]
    change (seeds m).map (draw m j l) = ((latent.prod U).prod W).map _
    rw [←projection.map_eq,Measure.map_map (fM.prodMap measurable_id) projection.measurable];rfl
  letI : IsProbabilityMeasure (densityMeasure (normalizedDensity latentWeight)) := inferInstanceAs (IsProbabilityMeasure latent)
  have law : (latent.prod U).map F=densityMeasure (rawPdf m j) := by
    apply extend_density (p:=normalizedDensity latentWeight) (T:=fun (p : ℝ×(Fin j→ℝ)) i => safeWidth m p.1*p.2 i) (q:=fun p : ℝ×(Fin j→ℝ)=>∏i:Fin j,uniformPdf (safeWidth m p.1) (p.2 i)) U (weight_meas.div_const _) (fun x=>div_nonneg (weight_nonneg x) weight_pos.le)
      (by unfold safeWidth;fun_prop)
    · apply Finset.measurable_prod;intro i _
      exact uniform_meas.comp ((by dsimp [safeWidth];fun_prop : Measurable (fun p : ℝ×(Fin j→ℝ)=>safeWidth m p.1)).prodMk ((measurable_pi_apply i).comp measurable_snd))
    · intro z
      let ν := (unitLaw.map (fun u => safeWidth m z*u))
      have lawν : ν=densityMeasure (uniformPdf (safeWidth m z)) := uniform_scale (safe_pos ..)
      haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (μ:=unitLaw) (f:=(safeWidth m z*·)) (by fun_prop)).mpr inferInstance
      haveI : IsProbabilityMeasure (densityMeasure (uniformPdf (safeWidth m z))) := lawν ▸ (inferInstance : IsProbabilityMeasure ν)
      have meas : Measurable (uniformPdf (safeWidth m z)) := measurable_const.indicator measurableSet_Icc
      have nn (t) : 0≤uniformPdf (safeWidth m z) t := indicator_nonneg (fun _ _=>(inv_pos.mpr (safe_pos ..)).le) t
      have h := (fintype_law (ι:=Fin j) (fun _=>unitLaw) (fun _=>ν) (fun _ u=>safeWidth m z*u) (fun _=>⟨by fun_prop,rfl⟩)).map_eq
      exact h.trans (by simp_rw [lawν]; exact dens_pi _ (fun _=>meas) (fun _=>nn) (fun _=>dens_integrable meas nn))
  have Wlaw : W=densityMeasure (fun p : Fin l→ℝ => ∏i:Fin l,noisePdf m i (p i)) := by
    letI (i : Fin l) : IsProbabilityMeasure (densityMeasure (noisePdf m i)) := noise_density m i ▸ (inferInstance : IsProbabilityMeasure (noiseLaw m i))
    dsimp [W];simp_rw [noise_density]
    exact dens_pi (ι:=Fin l) (fun (i:Fin l)=>noisePdf m i) (fun i=>noise_meas m i) (fun i=>noise_nn m i) (fun i=>dens_integrable (noise_meas m i) (noise_nn m i))
  rw [fact,law,Wlaw]
  exact dens_prod (raw_meas ..) (Finset.measurable_prod _ fun i _=>(noise_meas m i).comp (measurable_pi_apply i)) (raw_nn m j)

end ProcessInformation
