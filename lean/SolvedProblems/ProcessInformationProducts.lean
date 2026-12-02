module

public import SolvedProblems.ProcessInformationLatent
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal
variable {ι : Type*} [Fintype ι]

theorem dens_prod {A B : Type*} [MeasureSpace A] [MeasureSpace B]
    [SFinite (volume:Measure A)] [SFinite (volume:Measure B)] {f:A→ℝ} {g:B→ℝ}
    (mf:Measurable f) (mg:Measurable g) (nf : ∀x,0≤f x) :
    (densityMeasure f).prod (densityMeasure g)=densityMeasure (fun x : A×B => f x.1*g x.2) := by
  unfold densityMeasure; rw [prod_withDensity mf.real_toNNReal.coe_nnreal_ennreal mg.real_toNNReal.coe_nnreal_ennreal]
  congr 1;funext x;exact (ENNReal.ofReal_mul (nf _)).symm

theorem dens_pi {A : ι→Type*} [∀i,MeasureSpace (A i)] [∀i,SigmaFinite (volume:Measure (A i))]
    (f : ∀i,A i→ℝ) (mf:∀i,Measurable (f i)) (nn:∀i x,0≤f i x)
    (int : ∀i,Integrable (f i)) [∀i,IsProbabilityMeasure (densityMeasure (f i))] :
    Measure.pi (fun i=>densityMeasure (f i))=densityMeasure (fun x : ∀i,A i => ∏i,f i (x i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  change (volume.withDensity _ _) = _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x in Set.univ.pi s,ENNReal.ofReal (∏i,f i (x i)))=_
  change (∫⁻ x, ENNReal.ofReal (∏i,f i (x i)) ∂(Measure.pi fun i => (volume:Measure (A i))).restrict (Set.univ.pi s))=_
  rw [Measure.restrict_pi_pi,←ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep (fun i=>(int i).restrict (s:=s i)))
    (ae_of_all _ (fun x => Finset.prod_nonneg fun i _ => nn i (x i))),integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (nn i))]
  apply Finset.prod_congr rfl;intro i _
  rw [densityMeasure,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal ((int i).restrict (s:=s i)) (ae_of_all _ (nn i))

theorem dens_integrable {A : Type*} [MeasureSpace A] {f : A→ℝ} (mf : Measurable f) (nf : ∀x,0≤f x)
    [IsProbabilityMeasure (densityMeasure f)] : Integrable f := by
  simpa using (density_integrable (ρ:=f) mf nf (fun _=>1)).mp (integrable_const 1)

theorem fintype_law {A B : ι→Type*} [∀i,MeasurableSpace (A i)] [∀i,MeasurableSpace (B i)]
    (μ : ∀i, Measure (A i)) [∀i,IsProbabilityMeasure (μ i)]
    (ν : ∀i, Measure (B i)) [∀i,IsProbabilityMeasure (ν i)]
    (g : ∀i,A i→B i) (h : ∀i,MeasurePreserving (g i) (μ i) (ν i)) :
    MeasurePreserving (fun x i=>g i (x i)) (Measure.pi μ) (Measure.pi ν) := measurePreserving_pi μ ν h

def finRange (n : ℕ) : Fin n ≃ ↥(Finset.range n) where
  toFun i := ⟨i,Finset.mem_range.mpr i.isLt⟩
  invFun i := ⟨i,Finset.mem_range.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fin_coords {A : Type*} [MeasurableSpace A] (μ : ℕ→Measure A) [∀i,IsProbabilityMeasure (μ i)] (n : ℕ) :
    MeasurePreserving (fun x : ℕ→A => fun i : Fin n=>x i) (Measure.infinitePi μ) (Measure.pi fun i:Fin n=>μ i) := by
  classical
  let e := finRange n
  let T := fun x : ↥(Finset.range n)→A => fun i : Fin n => x (e i)
  have h : MeasurePreserving T (Measure.pi fun i : ↥(Finset.range n)=>μ i) (Measure.pi fun i : Fin n=>μ i) := by
    exact measurePreserving_piCongrLeft (fun i : Fin n=>μ i) e.symm
  have g : MeasurePreserving (Finset.range n).restrict (Measure.infinitePi μ) (Measure.pi fun i : ↥(Finset.range n)=>μ i) :=
    ⟨measurable_restrict _,Measure.infinitePi_map_restrict μ⟩
  exact h.comp g

end ProcessInformation
