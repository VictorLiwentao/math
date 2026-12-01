module

public import SolvedProblems.InformationCrossingDensities
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Set Filter
variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}

theorem signed_integral {X D : Ω→ℝ} (hD : Integrable D m) (hm : (∫u,D u ∂m)=0)
    (prod : Integrable (fun u=>X u*D u) m)
    (order : ∀u v,D u<0→0<D v→X u≤X v) : 0≤∫u,X u*D u ∂m := by
  have zero (d : D=ᵐ[m] 0) : (∫u,X u*D u ∂m)=0 := by
    rw [←integral_zero Ω ℝ];apply integral_congr_ae
    filter_upwards [d] with u hu;simp [hu]
  by_cases plus:∃v,0<D v
  · by_cases minus:∃u,D u<0
    · obtain ⟨w,hw⟩:=plus;obtain ⟨z,hz⟩:=minus
      let B:=X '' {u | D u<0}
      have ne : B.Nonempty:=⟨X z,z,hz,rfl⟩
      have bounded : BddAbove B:=⟨X w,by rintro _ ⟨u,hu,rfl⟩;exact order u w hu hw⟩
      let c:=sSup B
      have sign (u : Ω) : 0≤X u*D u-c*D u := by
        rw [←sub_mul];rcases lt_trichotomy (D u) 0 with neg|eq|pos
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_csSup bounded ⟨u,neg,rfl⟩)) neg.le
        · simp [eq]
        · exact mul_nonneg (sub_nonneg.mpr (csSup_le ne (by rintro _ ⟨a,ha,rfl⟩;exact order a u ha pos))) pos.le
      have I:=integral_nonneg_of_ae (μ:=m) (ae_of_all _ sign)
      rwa [integral_sub prod (hD.const_mul c),integral_const_mul,hm,mul_zero,sub_zero] at I
    · push_neg at minus;rw [zero ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ minus) hD).mp hm)]
  · push_neg at plus
    have H : (fun u=> -D u)=ᵐ[m] 0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun u=>neg_nonneg.mpr (plus u))) hD.neg).mp (by rw [integral_neg,hm,neg_zero])
    rw [zero (by filter_upwards [H] with u hu;exact neg_eq_zero.mp hu)]

theorem squared_cost {X Y : Ω→ℝ} [IsProbabilityMeasure m] (hx : MemLp X 2 m) (hy : MemLp Y 2 m)
    (mean : (∫u,X u ∂m)=∫u,Y u ∂m) (order : ∀u w,Y u<X u→X w<Y w→X u≤X w) :
    (∫u,(Y u-X u)^2 ∂m) ≤ (∫u,(Y u)^2 ∂m)-(∫u,(X u)^2 ∂m) := by
  let D:=fun u=>Y u-X u
  have d : MemLp D 2 m:=hy.sub hx
  have dm : (∫u,D u ∂m)=0 := by rw [show D=fun u=>Y u-X u from rfl,integral_sub (hy.integrable (by norm_num)) (hx.integrable (by norm_num)),mean,sub_self]
  have xd := hx.integrable_mul d
  have sign := signed_integral (X:=X) (D:=D) (d.integrable (by norm_num)) dm xd (fun u w hu hw=>order u w (sub_neg.mp hu) (sub_pos.mp hw))
  have xx : Integrable (fun u=>(X u)^2) m := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mp hx
  have yy : Integrable (fun u=>(Y u)^2) m := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy
  have eq (u : Ω) : (Y u-X u)^2=((Y u)^2-(X u)^2)-2*(X u*D u) := by dsimp [D];ring
  simp_rw [eq]
  rw [integral_sub (f:=fun u=>Y u^2-X u^2) (g:=fun u=>2*(X u*D u)) (yy.sub xx) (xd.const_mul 2),integral_sub yy xx,integral_const_mul];linarith

/-- A genuine joint law with the prescribed marginals attains the indicated
upper bound on quadratic cost whenever the cdfs cross in the prescribed order. -/
theorem cost_bound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : MemLp id 2 μ) (hy : MemLp id 2 ν) (mean : (∫x,x ∂μ)=∫x,x ∂ν) (ord : OrderedCrossing μ ν) :
    (∫z : ℝ×ℝ,(z.2-z.1)^2 ∂joint μ ν)≤(∫y,y^2 ∂ν)-(∫x,x^2 ∂μ) := by
  let X:=quantile μ;let Y:=quantile ν
  have mX : MeasurePreserving X uniform μ:=⟨measurable_quantile _,quantile_map _⟩
  have mY : MeasurePreserving Y uniform ν:=⟨measurable_quantile _,quantile_map _⟩
  have moments (m : Measure ℝ) [IsProbabilityMeasure m] (f : ℝ→ℝ) (mf : Measurable f) :
      (∫u,f (quantile m u) ∂uniform)=∫x,f x ∂m := by
    calc
      _=∫x,f x ∂uniform.map (quantile m) := (integral_map (measurable_quantile m).aemeasurable mf.aestronglyMeasurable).symm
      _=_ := by rw [quantile_map]
  have eq : (∫u,X u ∂uniform)=∫u,Y u ∂uniform :=
    (moments μ id measurable_id).trans (mean.trans (moments ν id measurable_id).symm)
  have sep (u w) (hn : Y u<X u) (hp : X w<Y w) : X u≤X w := by
    have valid {i} {m k : Measure ℝ} (e : quantile m i<quantile k i) : i∈Ioo (0:ℝ) 1 := by
      by_contra no;simp [quantile,no] at e
    exact separate_quantiles ord (valid hp) (valid hn) hp hn
  have bound:=squared_cost (m:=uniform) (X:=X) (Y:=Y) (hx.comp_measurePreserving mX) (hy.comp_measurePreserving mY) eq sep
  rw [joint,integral_map ((measurable_quantile μ).prodMk (measurable_quantile ν)).aemeasurable (by fun_prop)]
  exact bound.trans_eq (congrArg₂ (·-·) (moments ν (fun x=>x^2) (by fun_prop)) (moments μ (fun x=>x^2) (by fun_prop)))

end InformationTransport
