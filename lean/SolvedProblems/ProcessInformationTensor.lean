module

public import SolvedProblems.ProcessInformationProducts

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

theorem pos_mul {x y:ℝ} (hx:0≤x) (hy:0≤y) : 0<x*y ↔ 0<x ∧ 0<y := by
  constructor
  · intro h
    constructor
    · apply lt_of_le_of_ne hx;intro e;simp [←e] at h
    · apply lt_of_le_of_ne hy;intro e;simp [←e] at h
  · rintro ⟨a,b⟩;exact mul_pos a b

theorem pos_prod {ι:Type*} {s:Finset ι} {f:ι→ℝ} (nn:∀i∈s,0≤f i) :
    0<∏i∈s,f i ↔ ∀i∈s,0<f i := by
  constructor
  · intro h i hi
    apply lt_of_le_of_ne (nn i hi);intro eq
    have Z := Finset.prod_eq_zero hi eq.symm
    linarith
  · exact Finset.prod_pos

/-- Basic closure of nonnegative log-concave densities under independent products. -/
def LogDensity {A : Type*} [AddCommMonoid A] [Module ℝ A] (f : A→ℝ) :=
  ConvexOn ℝ {x|0<f x} (information f)

theorem logDensity_prod {A B : Type*} [AddCommMonoid A] [Module ℝ A] [AddCommMonoid B] [Module ℝ B]
    {f:A→ℝ} {g:B→ℝ} (nf:∀x,0≤f x) (ng:∀x,0≤g x) (lf:LogDensity f) (lg:LogDensity g) :
    LogDensity (fun p:A×B=>f p.1*g p.2) := by
  have pos (p:A×B) : 0<f p.1*g p.2 ↔ 0<f p.1 ∧ 0<g p.2 := pos_mul (nf _) (ng _)
  have cv : Convex ℝ {p:A×B | 0<f p.1*g p.2} := by
    intro x hx y hy a b ha hb hab
    exact (pos _).mpr ⟨lf.1 ((pos x).mp hx).1 ((pos y).mp hy).1 ha hb hab,
      lg.1 ((pos x).mp hx).2 ((pos y).mp hy).2 ha hb hab⟩
  refine ⟨cv,?_⟩
  intro x hx y hy a b ha hb hab
  have d (p:A×B) (hp:0<f p.1*g p.2) : information (fun t:A×B=>f t.1*g t.2) p=information f p.1+information g p.2 := by
    simp [information,Real.log_mul ((pos p).mp hp).1.ne' ((pos p).mp hp).2.ne',add_comm]
  rw [d _ (cv hx hy ha hb hab),d x hx,d y hy]
  have F := lf.2 ((pos x).mp hx).1 ((pos y).mp hy).1 ha hb hab
  have G := lg.2 ((pos x).mp hx).2 ((pos y).mp hy).2 ha hb hab
  simpa [smul_eq_mul,mul_add,add_add_add_comm] using add_le_add F G

theorem logDensity_pi {ι:Type*} [Fintype ι] {A:ι→Type*} [∀i,AddCommMonoid (A i)] [∀i,Module ℝ (A i)]
    (f:∀i,A i→ℝ) (nf:∀i x,0≤f i x) (lf:∀i,LogDensity (f i)) :
    LogDensity (fun p:∀i,A i=>∏i,f i (p i)) := by
  classical
  have pos (p:∀i,A i) : 0<∏i,f i (p i) ↔ ∀i,0<f i (p i) := by
    simpa using pos_prod (s:=Finset.univ) (fun i _=>nf i (p i))
  have cv : Convex ℝ {p:∀i,A i | 0<∏i,f i (p i)} := by
    intro x hx y hy a b ha hb hab
    exact (pos _).mpr fun i=>(lf i).1 ((pos _).mp hx i) ((pos _).mp hy i) ha hb hab
  refine ⟨cv,?_⟩
  intro x hx y hy a b ha hb hab
  have d (p:∀i,A i) (hp:0<∏i,f i (p i)) : information (fun t:∀i,A i=>∏i,f i (t i)) p=∑i,information (f i) (p i) := by
    simp [information,Real.log_prod (fun i _=>((pos p).mp hp i).ne')]
  rw [d _ (cv hx hy ha hb hab),d _ hx,d _ hy]
  change _≤a*(_)+b*(_)
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>(lf i).2 ((pos _).mp hx i) ((pos _).mp hy i) ha hb hab)

theorem info_pi_ae {ι : Type*} [Fintype ι] {A : ι→Type*} [∀i,MeasureSpace (A i)]
    (f:∀i,A i→ℝ) (mf:∀i, Measurable (f i)) (nf:∀i x,0≤f i x)
    [∀i, IsProbabilityMeasure (densityMeasure (f i))] :
    ∀ᵐp ∂Measure.pi (fun i=>densityMeasure (f i)),
      information (fun t:∀i,A i=>∏i,f i (t i)) p=∑i,information (f i) (p i) := by
  have hi (i:ι) : ∀ᵐx ∂densityMeasure (f i),0<f i x := (ae_withDensity_iff (mf i).ennreal_ofReal).mpr
    (ae_of_all _ (fun _ h=>ENNReal.ofReal_ne_zero_iff.mp h))
  have all := ae_all_iff.mpr (fun i=>(measurePreserving_eval (fun i=>densityMeasure (f i)) i).quasiMeasurePreserving.ae (hi i))
  filter_upwards [all] with p hp
  simp [information,Real.log_prod (fun i _=>(hp i).ne')]

end ProcessInformation
