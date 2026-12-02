module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section

section
namespace AnalyticHalfspaceLaws
open Set Polynomial

/-- A nonzero odd trigonometric polynomial can meet any prescribed finite list of
homogeneous linear constraints on its coefficients. -/
theorem null_coefficients {ι : Type*} [Fintype ι]
    (A : ι → Fin (Fintype.card ι+1) → ℝ) :
    ∃ c : Fin (Fintype.card ι+1) → ℝ, c≠0 ∧ ∀ j, ∑ i, c i*A j i = 0 := by
  let L : (Fin (Fintype.card ι+1) → ℝ) →ₗ[ℝ] (ι → ℝ) := {
    toFun := fun c j => ∑ i, c i*A j i
    map_add' := by intro x y; funext j; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro t x; funext j; simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc] }
  have ne : LinearMap.ker L≠⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_pi])
  obtain ⟨c,hc,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨c,nz,fun j => congrFun (LinearMap.mem_ker.mp hc) j⟩

def profile {m : ℕ} (c : Fin m → ℝ) (t : ℝ) := ∑ i, c i*(Real.sin t)^(2*(i:ℕ)+1)

theorem profile_odd {m : ℕ} (c : Fin m → ℝ) (t : ℝ) : profile c (-t) = -profile c t := by
  simp [profile,Real.sin_neg,pow_add,pow_mul,Finset.sum_neg_distrib]

theorem profile_nonzero {m : ℕ} {c : Fin m → ℝ} (hc : c≠0) : ∃ t, profile c t ≠ 0 := by
  classical
  let P : ℝ[X] := ∑ i : Fin m, monomial (2*(i:ℕ)+1) (c i)
  by_contra! h
  have z : P=0 := P.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite (show (-1:ℝ)<1 by norm_num)).mono (by
    intro x hx
    have e := h (Real.arcsin x)
    rw [profile,Real.sin_arcsin hx.1.le hx.2.le] at e
    simpa [Polynomial.IsRoot,P,eval_finsetSum,eval_monomial] using e))
  apply hc
  funext i
  have u := congrArg (fun q : ℝ[X] => q.coeff (2*(i:ℕ)+1)) z
  have eq (j : Fin m) : (2*(j:ℕ)+1=2*(i:ℕ)+1) ↔ j=i := by constructor <;> intro e <;> first | exact Fin.ext (by omega) | simp [e]
  simpa [P,finsetSum_coeff,coeff_monomial,eq,Fin.val_inj] using u

end AnalyticHalfspaceLaws
end

section
namespace AnalyticHalfspaceLaws
open Real
open scoped ContDiff

def line {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) (t : ℝ) := f (x+t • v)

def Controlled {d : ℕ} (f : (Fin d → ℝ) → ℝ) := ∃ C≥(0:ℝ), ∀ x v, ContDiff ℝ ∞ (line f x v) ∧
    ∀ t : ℝ, |line f x v t|≤C ∧ |deriv (line f x v) t|≤C*‖v‖ ∧
      |deriv (deriv (line f x v)) t|≤C*‖v‖^2

theorem controlled_const {d : ℕ} (c : ℝ) : Controlled (fun _ : Fin d → ℝ => c) := by
  refine ⟨|c|,abs_nonneg _,fun x v => ⟨contDiff_const,fun t => ?_⟩⟩
  change |c|≤|c| ∧ |deriv (fun _ : ℝ => c) t|≤_ ∧ |deriv (deriv (fun _ : ℝ => c)) t|≤_
  simp only [deriv_const',abs_zero,le_refl,true_and]
  exact ⟨by positivity,by positivity⟩

theorem Controlled.add {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun x => f x+g x) := by
  obtain ⟨C,c,fc⟩ := hf; obtain ⟨D,dn,gc⟩ := hg
  refine ⟨C+D,by positivity,fun x v => ?_⟩
  obtain ⟨sm,bd⟩ := fc x v; obtain ⟨sn,bn⟩ := gc x v
  let F := line f x v; let G := line g x v
  have f1 := (contDiff_infty_iff_deriv.mp sm).1
  have g1 := (contDiff_infty_iff_deriv.mp sn).1
  have f2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp sm).2).1
  have g2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp sn).2).1
  refine ⟨sm.add sn,fun t => ?_⟩
  have a := bd t; have b := bn t
  change |F t+G t|≤_ ∧ |deriv (F+G) t|≤_ ∧ |deriv (deriv (F+G)) t|≤_
  have eq : deriv (F+G) = deriv F+deriv G := funext (fun t => deriv_add (f1 t) (g1 t))
  rw [eq,deriv_add (f2 t) (g2 t)]
  exact ⟨(abs_add_le ..).trans (add_le_add a.1 b.1),by simpa [add_mul] using (abs_add_le ..).trans (add_le_add a.2.1 b.2.1),
    by simpa [add_mul] using (abs_add_le ..).trans (add_le_add a.2.2 b.2.2)⟩

theorem Controlled.mul {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun x => f x*g x) := by
  obtain ⟨C,c,fc⟩ := hf; obtain ⟨D,dn,gc⟩ := hg
  refine ⟨4*C*D,by positivity,fun x v => ?_⟩
  obtain ⟨sm,bd⟩ := fc x v; obtain ⟨sn,bn⟩ := gc x v
  let F := line f x v; let G := line g x v
  have f1 := (contDiff_infty_iff_deriv.mp sm).1
  have g1 := (contDiff_infty_iff_deriv.mp sn).1
  have f2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp sm).2).1
  have g2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp sn).2).1
  refine ⟨sm.mul sn,fun t => ?_⟩
  obtain ⟨f0,fd,fs⟩ := bd t; obtain ⟨g0,gd,gs⟩ := bn t
  change |F t*G t|≤_ ∧ |deriv (F*G) t|≤_ ∧ |deriv (deriv (F*G)) t|≤_
  have eq : deriv (F*G) = deriv F*G+F*deriv G := funext (fun s => deriv_mul (f1 s) (g1 s))
  rw [eq,deriv_add ((f2 t).mul (g1 t)) ((f1 t).mul (g2 t)),deriv_mul (f2 t) (g1 t),deriv_mul (f1 t) (g2 t)]
  let V := ‖v‖
  have vn : 0≤V := norm_nonneg _
  have bound {r s R S : ℝ} (rr : |r|≤R) (ss : |s|≤S) : |r*s|≤R*S := by
    rw [abs_mul]; exact mul_le_mul rr ss (abs_nonneg _) ((abs_nonneg r).trans rr)
  refine ⟨(bound f0 g0).trans (by nlinarith [mul_nonneg c dn]),?_,?_⟩
  · apply (abs_add_le ..).trans
    exact (add_le_add (bound fd g0) (bound f0 gd)).trans (by nlinarith [mul_nonneg (mul_nonneg c dn) (norm_nonneg v)])
  · apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) (abs_add_le ..)).trans
    have b := add_le_add (add_le_add (bound fs g0) (bound fd gd)) (add_le_add (bound fd gd) (bound f0 gs))
    exact b.trans_eq (by ring)

theorem Controlled.pow {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Controlled f) (n : ℕ) : Controlled (fun x => f x^n) := by
  induction n with
  | zero => simpa using controlled_const (d:=d) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem controlled_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ) (h : ∀ i∈s, Controlled (f i)) :
    Controlled (fun x => ∑ i∈s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using controlled_const (d:=d) 0
  | insert a s ha ih => simpa [ha] using (h a (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem controlled_prod {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ) (h : ∀ i∈s, Controlled (f i)) :
    Controlled (fun x => ∏ i∈s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using controlled_const (d:=d) 1
  | insert a s ha ih => simpa [ha] using (h a (Finset.mem_insert_self ..)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end AnalyticHalfspaceLaws
end

section
namespace AnalyticHalfspaceLaws
open Real
open scoped ContDiff

theorem controlled_coordinate {d : ℕ} (i : Fin d) (a : ℝ) (f f' f'' : ℝ → ℝ) (sm : ContDiff ℝ ∞ f)
    (der : ∀ t, HasDerivAt f (f' t) t) (der2 : ∀ t, HasDerivAt f' (f'' t) t)
    {C : ℝ} (nn : 0≤C) (bd : ∀ t, |f t|≤C ∧ |f' t|≤C ∧ |f'' t|≤C) :
    Controlled (fun x : Fin d → ℝ => f (a*x i)) := by
  let A := 1+|a|
  have an : 1≤A := by dsimp [A]; linarith [abs_nonneg a]
  have asq : A≤A^2 := by nlinarith [mul_nonneg (by linarith : 0≤A-1) (by linarith : 0≤A)]
  refine ⟨C*A^2,by positivity,fun x v => ?_⟩
  let u := fun t : ℝ => a*(x i+t*v i)
  have du (t : ℝ) : HasDerivAt u (a*v i) t := by
    convert! (((hasDerivAt_id t).mul_const (v i)).const_add (x i)).const_mul a using 1 <;> simp [u]
  have eq : line (fun z : Fin d → ℝ => f (a*z i)) x v = f ∘ u := rfl
  rw [eq]
  refine ⟨sm.comp (by dsimp [u]; fun_prop),fun t => ?_⟩
  have eqd : deriv (f ∘ u) = fun s => f' (u s)*(a*v i) := funext fun s => ((der _).comp s (du s)).deriv
  have eqs : deriv (fun s => f' (u s)*(a*v i)) t = f'' (u t)*(a*v i)*(a*v i) := (((der2 _).comp t (du t)).mul_const _).deriv
  rw [eqd,eqs]
  have b := bd (u t)
  have vi : |v i|≤‖v‖ := norm_le_pi_norm v i
  have va : |a*v i| ≤ A*‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (by dsimp [A]; linarith) vi (abs_nonneg _) (by linarith)
  refine ⟨b.1.trans (by nlinarith [mul_nonneg nn (by linarith : 0≤A^2-1)]),?_,?_⟩
  · rw [abs_mul]
    have u1 := mul_le_mul b.2.1 va (abs_nonneg _) nn
    exact u1.trans (by nlinarith [mul_nonneg (mul_nonneg nn (norm_nonneg v)) (sub_nonneg.mpr asq)])
  · rw [abs_mul,abs_mul]
    have u1 := mul_le_mul b.2.2 va (abs_nonneg _) nn
    exact (mul_le_mul u1 va (abs_nonneg _) (by nlinarith [mul_nonneg nn (mul_nonneg (by linarith : 0≤A) (norm_nonneg v))])).trans_eq (by ring)

theorem controlled_sine {d : ℕ} (i : Fin d) (a : ℝ) : Controlled (fun x : Fin d → ℝ => sin (a*x i)) := by
  apply controlled_coordinate i a sin cos (fun x => -sin x) contDiff_sin hasDerivAt_sin hasDerivAt_cos (C:=1) zero_le_one
  exact fun t => ⟨abs_sin_le_one t,abs_cos_le_one t,by simp [abs_sin_le_one]⟩

def concentrate (t : ℝ) := exp (-(3/2)*t^2)
theorem concentrate_analytic (t : ℝ) : AnalyticAt ℝ concentrate t :=
  analyticAt_rexp.comp (analyticAt_const.mul (analyticAt_id.pow 2))

theorem controlled_concentrate {d : ℕ} (i : Fin d) : Controlled (fun x : Fin d → ℝ => concentrate (x i)) := by
  let f' := fun t : ℝ => -3*t*concentrate t
  let f'' := fun t : ℝ => (9*t^2-3)*concentrate t
  have h1 (t : ℝ) : HasDerivAt concentrate (f' t) t := by
    convert! (((hasDerivAt_pow 2 t).const_mul (-(3/2):ℝ)).exp) using 1 <;> simp [concentrate,f'] <;> ring
  have h2 (t : ℝ) : HasDerivAt f' (f'' t) t := by
    convert! (((hasDerivAt_id t).const_mul (-3)).mul (h1 t)) using 1 <;> simp [f',f''] <;> ring
  have sm : ContDiff ℝ ∞ concentrate := by unfold concentrate; fun_prop
  have bc (t : ℝ) : |concentrate t|≤12 ∧ |f' t|≤12 ∧ |f'' t|≤12 := by
    have pp : 0<concentrate t := exp_pos _
    have le : concentrate t≤1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have e : 1+(3/2)*t^2≤exp ((3/2)*t^2) := by linarith [Real.add_one_le_exp ((3/2)*t^2)]
    have key : exp ((3/2)*t^2)*concentrate t = 1 := by rw [concentrate,←exp_add]; ring_nf; simp
    have pr := mul_le_mul_of_nonneg_right e pp.le
    have ts : t^2*concentrate t≤1 := by nlinarith [mul_nonneg (sq_nonneg t) pp.le]
    have ta : |t| *concentrate t≤2 := by
      have z : |t|≤1+t^2 := by nlinarith [sq_abs t,sq_nonneg (|t|-1)]
      nlinarith [mul_le_mul_of_nonneg_right z pp.le]
    refine ⟨by rw [abs_of_pos pp]; linarith,?_,?_⟩
    · dsimp [f']; rw [abs_mul,abs_mul,abs_of_pos pp]; norm_num; linarith
    · dsimp [f'']; apply abs_le.mpr; constructor <;> nlinarith [mul_nonneg (sq_nonneg t) pp.le]
  simpa using controlled_coordinate i 1 concentrate f' f'' sm h1 h2 (by norm_num : (0:ℝ)≤12) bc

end AnalyticHalfspaceLaws
end

section
namespace AnalyticHalfspaceLaws
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal

abbrev Space (d : ℕ) := Fin d → ℝ
def standard (d : ℕ) (x : Space d) := ∏ i, gaussianPDFReal 0 1 (x i)
def mono {d : ℕ} (j : Fin d → ℕ) (x : Space d) := ∏ i, (x i)^(j i)
def sq {d : ℕ} (x : Space d) := ∑ i,(x i)^2
def gaussianConst (d : ℕ) := (√(2*π))⁻¹^d

theorem standard_eq (d : ℕ) (x : Space d) : standard d x = gaussianConst d * exp (-sq x/2) := by
  unfold standard gaussianConst sq
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,←Real.exp_sum]
  congr 2
  rw [←Finset.sum_div,Finset.sum_neg_distrib]

theorem standard_pos (d : ℕ) (x : Space d) : 0<standard d x := Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ 1 _ one_ne_zero

theorem standard_integrates (d : ℕ) : ∫ x, standard d x = 1 := by
  unfold standard
  rw [integral_fin_nat_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero]

theorem scalar_moment (j : ℕ) : Integrable (fun t : ℝ => t^j*gaussianPDFReal 0 1 t) := by
  have I := (integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (s:=(j:ℝ)) (by norm_num) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg j))).const_mul (√(2*π))⁻¹
  apply I.congr
  filter_upwards with x
  simp [gaussianPDFReal,div_eq_mul_inv,Real.rpow_natCast,mul_left_comm,mul_comm,mul_assoc]

theorem standard_moment {d : ℕ} (j : Fin d → ℕ) : Integrable (fun x : Space d => mono j x*standard d x) := by
  have I := Integrable.fin_nat_prod (fun i : Fin d => scalar_moment (j i))
  apply I.congr
  filter_upwards with x
  simp [mono,standard,Finset.prod_mul_distrib]

theorem standard_integrable (d : ℕ) : Integrable (standard d) := by
  simpa [mono] using standard_moment (d:=d) (fun _ => 0)

theorem standard_even (d : ℕ) (x : Space d) : standard d (-x)=standard d x := by simp [standard_eq,sq]

theorem standard_scaled (d : ℕ) (x : Space d) : standard d ((2:ℝ) • x) =
    standard d x * (∏ i, exp (-(3/2)*(x i)^2)) := by
  rw [standard_eq,standard_eq,←Real.exp_sum,mul_assoc,←Real.exp_add]
  congr 2
  simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
  ring

theorem standard_analytic (d : ℕ) (p : Space d) : AnalyticAt ℝ (standard d) p := by
  rw [show standard d = (fun x => gaussianConst d*exp (-sq x/2)) from funext (standard_eq d)]
  have h : AnalyticAt ℝ (sq (d:=d)) p :=
    Finset.analyticAt_fun_sum _ (fun i _ => ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => ℝ) i).analyticAt p).pow 2)
  simp_rw [div_eq_mul_inv]
  exact analyticAt_const.mul (analyticAt_rexp.comp (h.neg.mul analyticAt_const))

theorem mono_meas {d : ℕ} (j : Fin d → ℕ) : Measurable (mono j) := by unfold mono; fun_prop

theorem standard_upper (d : ℕ) (x : Space d) : standard d x≤gaussianConst d := by
  have nn : 0≤sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [standard_eq]
  have e : exp (-sq x/2)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left e (by unfold gaussianConst; positivity)).trans_eq (mul_one _)

end AnalyticHalfspaceLaws
end

section
namespace AnalyticHalfspaceLaws
open Set MeasureTheory
open scoped Pointwise

def centralCut {d : ℕ} (L : Space d →L[ℝ] ℝ) := {x | 0≤L x}
theorem centralCut_meas {d : ℕ} (L : Space d →L[ℝ] ℝ) : MeasurableSet (centralCut L) :=
  measurableSet_le measurable_const L.continuous.measurable

def dilDiff {d : ℕ} (f : Space d → ℝ) (x : Space d) := f x-(2:ℝ)^d*f ((2:ℝ) • x)

theorem centralCut_invariant {d : ℕ} (L : Space d →L[ℝ] ℝ) : (2:ℝ) • centralCut L = centralCut L := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2:ℝ)≠0)]
  change 0≤L ((2:ℝ)⁻¹ • x) ↔ 0≤L x
  rw [map_smul,smul_eq_mul]; constructor <;> intro e <;> linarith

theorem dilDiff_region {d : ℕ} (f : Space d → ℝ) (hi : Integrable f) (S : Set (Space d))
    (cone : (2:ℝ) • S=S) : ∫ x in S,dilDiff f x=0 := by
  have I := hi.comp_smul (by norm_num : (2:ℝ)≠0)
  change (∫ x in S,f x-(2:ℝ)^d*f ((2:ℝ) • x))=0
  rw [integral_sub hi.integrableOn (I.integrableOn.const_mul _),integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos volume f S (by norm_num : (0:ℝ)<2),cone,Module.finrank_pi, Fintype.card_fin,smul_eq_mul]
  field_simp; ring

theorem dilDiff_nonzero {d : ℕ} (hd : 0<d) {f : Space d → ℝ} (ne : ∃ p,f p≠0)
    {C : ℝ} (bd : ∀ x, |f x|≤C) : ∃ x, dilDiff f x ≠ 0 := by
  by_contra! z
  have eq (x : Space d) : f ((2:ℝ)⁻¹ • x) = (2:ℝ)^d*f x := by
    have e := z ((2:ℝ)⁻¹ • x)
    simpa [dilDiff,sub_eq_zero] using e
  obtain ⟨x,zx⟩ := ne
  have scaleIter (m : ℕ) : f (((2:ℝ)⁻¹)^m • x) = ((2:ℝ)^d)^m *f x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_smul,eq,ih,pow_succ']; ring
  have base : (1:ℝ)<2^d := one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (C/|f x|) base
  have b := bd (((2:ℝ)⁻¹)^m • x)
  rw [scaleIter,abs_mul,abs_of_nonneg (by positivity)] at b
  exact (not_lt_of_ge b) ((div_lt_iff₀ (abs_pos.mpr zx)).mp hm)

theorem standard_cut {d : ℕ} (L : Space d →L[ℝ] ℝ) (nz : L≠0) :
    ∫ x in centralCut L, standard d x = 1/2 := by
  let S := centralCut L
  have sm : MeasurableSet S := centralCut_meas L
  have ne : LinearMap.ker (L:Space d →ₗ[ℝ] ℝ)≠⊤ := by
    intro e; apply nz; ext x
    have m : x∈LinearMap.ker (L:Space d →ₗ[ℝ] ℝ) := e ▸ Submodule.mem_top
    exact m
  have lev : ∀ᵐ x : Space d, L x≠0 := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule volume _ ne
  have ind : (fun x => S.indicator (standard d) (-x)) =ᵐ[volume] Sᶜ.indicator (standard d) := by
    filter_upwards [lev] with x hx
    rcases lt_or_gt_of_ne hx with neg|pos
    · have a : -x∈S := by change 0≤L (-x); simp [neg.le]
      have b : x∉S := not_le_of_gt neg
      simp [a,b,standard_even]
    · have a : -x∉S := by change ¬0≤L (-x); simp [pos]
      have b : x∈S := pos.le
      simp [a,b]
  have equal : (∫ x in S, standard d x) = ∫ x in Sᶜ, standard d x := by
    rw [←integral_indicator sm,←integral_indicator sm.compl]
    exact (integral_neg_eq_self (S.indicator (standard d)) volume).symm.trans (integral_congr_ae ind)
  have both := integral_add_compl sm (standard_integrable d)
  rw [standard_integrates] at both
  change (∫ x in S, standard d x) = 1/2
  linarith

end AnalyticHalfspaceLaws
end

section
namespace AnalyticHalfspaceLaws
open Set MeasureTheory Real
open scoped ContDiff Pointwise

def wave {d : ℕ} (j : Fin d) (i : ℕ) (r : ℝ) (x : Space d) := (sin (r*x j))^(2*i+1)
def raw {d : ℕ} (j : Fin d) (i : ℕ) (x : Space d) := standard d x*wave j i 1 x
def envelope {d : ℕ} (x : Space d) := ∏ i, concentrate (x i)
def factor {d : ℕ} (j : Fin d) (i : ℕ) (x : Space d) := wave j i 1 x+(-(2:ℝ)^d)*envelope x*wave j i 2 x

theorem raw_eq {d : ℕ} (j : Fin d) (i : ℕ) (x : Space d) : dilDiff (raw j i) x = standard d x*factor j i x := by
  dsimp [dilDiff,raw,factor,wave,envelope]
  rw [standard_scaled]; dsimp [concentrate]; ring

theorem factor_controlled {d : ℕ} (j : Fin d) (i : ℕ) : Controlled (factor j i) := by
  have env : Controlled (envelope (d:=d)) := controlled_prod Finset.univ _ (fun r _ => controlled_concentrate r)
  exact ((controlled_sine j 1).pow _).add (((controlled_const _).mul env).mul ((controlled_sine j 2).pow _))

theorem factor_analytic {d : ℕ} (j : Fin d) (i : ℕ) (p : Space d) : AnalyticAt ℝ (factor j i) p := by
  have comp (r : Fin d) : AnalyticAt ℝ (fun x : Space d => x r) p := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => ℝ) r).analyticAt p
  have sinp (t : ℝ) : AnalyticAt ℝ (wave j i t) p := (Real.analyticAt_sin.comp (analyticAt_const.mul (comp j))).pow _
  have env : AnalyticAt ℝ (envelope (d:=d)) p := Finset.analyticAt_fun_prod _ (fun r _ => (concentrate_analytic _).comp (comp r))
  exact (sinp 1).add ((analyticAt_const.mul env).mul (sinp 2))

theorem factor_odd {d : ℕ} (j : Fin d) (i : ℕ) (p : Space d) : factor j i (-p) = -factor j i p := by
  simp [factor,wave,envelope,concentrate,pow_add,pow_mul]; ring

theorem controlled_abs {d : ℕ} {u : Space d → ℝ} (hc : Controlled u) : ∃ C≥(0:ℝ), ∀ x, |u x|≤C := by
  obtain ⟨C,c,h⟩ := hc
  exact ⟨C,c,fun x => by simpa [line] using ((h x 0).2 0).1⟩

theorem multiplied_moment {d : ℕ} {u : Space d → ℝ} (uc : Controlled u) (cts : Continuous u)
    (j : Fin d → ℕ) : Integrable (fun x : Space d => mono j x*(standard d x*u x)) := by
  obtain ⟨C,c,b⟩ := controlled_abs uc
  have sc : Continuous (standard d) := continuous_iff_continuousAt.mpr (fun x => (standard_analytic d x).continuousAt)
  apply ((standard_moment j).abs.const_mul C).mono' ((mono_meas j).mul (sc.measurable.mul cts.measurable)).aestronglyMeasurable
  filter_upwards with x
  change |mono j x*(standard d x*u x)| ≤ C*|mono j x*standard d x|
  rw [←mul_assoc,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (b x) (abs_nonneg _)

theorem factor_int {d : ℕ} (j : Fin d) (i : ℕ) (e : Fin d → ℕ) :
    Integrable (fun x => mono e x*dilDiff (raw j i) x) := by
  simp_rw [raw_eq]
  exact multiplied_moment (factor_controlled j i) (continuous_iff_continuousAt.mpr (fun x => (factor_analytic j i x).continuousAt)) e

theorem raw_int {d : ℕ} (j : Fin d) (i : ℕ) : Integrable (raw j i) := by
  have cont : Continuous (wave j i 1) := by unfold wave; fun_prop
  change Integrable (fun x => standard d x*wave j i 1 x)
  simpa only [mono,wave,pow_zero,Finset.prod_const_one,one_mul] using multiplied_moment ((controlled_sine j 1).pow (2*i+1)) cont (fun _ => 0)

/-- The centered product Gaussian admits an odd, real-analytic relative perturbation
whose signed mass vanishes in all central halfspaces and whose low moments vanish. -/
theorem selected_factor (d k : ℕ) (hd : 0<d) : ∃ u : Space d → ℝ, (∀ x, AnalyticAt ℝ u x) ∧ Controlled u ∧
    (∀ x, u (-x) = -u x) ∧ (∃ x,u x≠0) ∧
    (∀ j : Fin d → ℕ, (∀ i, j i≤k) → ∫ x, mono j x*(standard d x*u x)=0) ∧
    ∀ S : Set (Space d), (2:ℝ) • S=S → ∫ x in S,standard d x*u x=0 := by
  classical
  let J := Fin d → Fin (k+1)
  let I := Fin (Fintype.card J+1)
  let z : Fin d := ⟨0,hd⟩
  let A (r : J) (i : I) := ∫ x, mono (fun l => ((r l:Fin (k+1)):ℕ)) x*dilDiff (raw z (i:ℕ)) x
  obtain ⟨c,hc,eq⟩ := null_coefficients A
  let u (x : Space d) := ∑ i : I,c i*factor z (i:ℕ) x
  let f (x : Space d) := ∑ i : I,c i*raw z (i:ℕ) x
  have sumid (x : Space d) : standard d x*u x=∑ i : I,c i*dilDiff (raw z (i:ℕ)) x := by
    dsimp [u]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [raw_eq]; ring
  have sumraw (x : Space d) : f x= standard d x*profile c (x z) := by
    dsimp [f,profile,raw,wave]; simp only [one_mul,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have split (x : Space d) : dilDiff f x = standard d x*u x := by
    rw [sumid]; simp only [dilDiff,f,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  refine ⟨u,fun x => Finset.analyticAt_fun_sum _ (fun i _ => analyticAt_const.mul (factor_analytic z i x)),
    controlled_sum _ _ (fun i _ => (controlled_const _).mul (factor_controlled z i)),?_,?_,?_,?_⟩
  · intro x; simp [u,factor_odd,Finset.sum_neg_distrib]
  · obtain ⟨t,ht⟩ := profile_nonzero hc
    have test : f (fun _ => t)≠0 := (sumraw _).trans_ne (mul_ne_zero (standard_pos ..).ne' ht)
    have bound (x : Space d) : |f x|≤gaussianConst d*∑ i : I, |c i| := by
      rw [sumraw,abs_mul,abs_of_pos (standard_pos ..)]
      apply mul_le_mul (standard_upper _ _) _ (abs_nonneg _) ((standard_pos d x).le.trans (standard_upper d x))
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply Finset.sum_le_sum
      intro i _
      simp only [abs_mul,abs_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)) (abs_nonneg _)).trans_eq (mul_one _)
    obtain ⟨p,pn⟩ := dilDiff_nonzero hd ⟨_,test⟩ bound
    exact ⟨p,right_ne_zero_of_mul ((split p).symm.trans_ne pn)⟩
  · intro j hj
    let r : J := fun i => ⟨j i,by have := hj i; omega⟩
    have e (x) : mono j x*(standard d x*u x) = ∑ i : I,c i*(mono j x*dilDiff (raw z (i:ℕ)) x) := by
      rw [sumid,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    simp_rw [e]
    rw [integral_finsetSum Finset.univ (fun (i : I) _ => (factor_int z (i:ℕ) j).const_mul (c i))]
    simp_rw [integral_const_mul]
    exact eq r
  · intro S cs
    simp_rw [sumid]
    have di (i : I) : Integrable (dilDiff (raw z (i:ℕ))) := (raw_int z i).sub (((raw_int z i).comp_smul (by norm_num : (2:ℝ)≠0)).const_mul _)
    rw [integral_finsetSum Finset.univ (fun (i : I) _ => (di i).integrableOn.const_mul (c i))]
    simp only [integral_const_mul, dilDiff_region _ (raw_int ..) S cs,mul_zero,Finset.sum_const_zero]

end AnalyticHalfspaceLaws
end

section
namespace AnalyticHalfspaceLaws
open Real Set
open scoped ContDiff

theorem norm_sq_le {d : ℕ} (v : Space d) : ‖v‖^2≤sq v := by
  have nn : 0≤sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bd : ‖v‖≤√(sq v) := (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr (fun i =>
    Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs,sq_abs]; exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)))
  nlinarith [Real.sq_sqrt nn,mul_self_le_mul_self (norm_nonneg _) bd]

theorem line_square {d : ℕ} (x v : Space d) (t : ℝ) :
    sq (x+t • v) = sq x+2*(∑ i, x i*v i)*t+sq v*t^2 := by
  simp only [sq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem log_curvature (d : ℕ) (u : Space d → ℝ) (hu : Controlled u) :
    ∃ ε > (0:ℝ), (∀ x, 0 < 1+ε*u x) ∧ ∀ x v : Space d,
    deriv (deriv (fun t : ℝ => log (standard d (x+t • v)*(1+ε*u (x+t • v))))) 0 ≤ -sq v/2 := by
  obtain ⟨C,c,cts⟩ := hu
  let ε := 1/(8*(C+1))
  have ep : 0<ε := by dsimp [ε]; positivity
  have small : ε*C≤1/8 := by dsimp [ε]; field_simp; linarith
  have uniform (x : Space d) : |u x|≤C := by simpa [line] using ((cts x 0).2 0).1
  have positive (x : Space d) : 1/2≤1+ε*u x := by
    have b := (abs_le.mp (uniform x)).1
    nlinarith [mul_le_mul_of_nonneg_left b ep.le]
  refine ⟨ε,ep,fun x => (by linarith [positive x]),fun x v => ?_⟩
  let f := line u x v
  obtain ⟨sm,bound⟩ := cts x v
  let a := fun t => 1+ε*f t
  let B := ∑ i, x i*v i
  let G := fun t : ℝ => log (gaussianConst d) - (sq x+2*B*t+sq v*t^2)/2
  have clean (t : ℝ) : log (standard d (x+t • v)*(1+ε*u (x+t • v)))=G t+log (a t) := by
    rw [Real.log_mul (standard_pos ..).ne' (by linarith [positive (x+t • v)]),
      standard_eq,Real.log_mul (by unfold gaussianConst; positivity) (exp_pos _).ne',Real.log_exp,line_square]
    dsimp [a,f,line,G,B]; ring
  have dg (t : ℝ) : HasDerivAt G (-B-sq v*t) t := by
    let q := ((hasDerivAt_id t).const_mul (2*B)).const_add (sq x)
    convert! (hasDerivAt_const t (log (gaussianConst d))).sub ((q.add ((hasDerivAt_pow 2 t).const_mul (sq v))).div_const 2) using 1 <;> simp [G] <;> ring
  have d2g (t : ℝ) : HasDerivAt (fun t => -B-sq v*t) (-sq v) t := by
    convert! (hasDerivAt_const t (-B)).sub ((hasDerivAt_id t).const_mul (sq v)) using 1 <;> simp <;> ring
  have fp := (contDiff_infty_iff_deriv.mp sm).1
  have fpp := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp sm).2).1
  have da (t : ℝ) : HasDerivAt a (ε*deriv f t) t := (((fp t).hasDerivAt.const_mul ε).const_add 1)
  have dn (t : ℝ) : a t≠0 := by change 1+ε*u (x+t • v)≠0; linarith [positive (x+t • v)]
  simp_rw [clean]
  let E := fun t => -B-sq v*t+(ε*deriv f t)/(a t)
  have e : deriv (fun t => G t+log (a t)) = E := funext fun t => ((dg t).add ((da t).log (dn t))).deriv
  rw [e]
  have dd := (d2g 0).add ((((fpp 0).hasDerivAt.const_mul ε).div (da 0) (dn 0)))
  rw [show deriv E 0= _ from dd.deriv]
  have ab : 1/2≤a 0 := positive _
  have apos : 0<a 0 := by linarith
  have z := (abs_le.mp (bound 0).2.2).2
  change deriv (deriv f) 0 ≤ C*‖v‖^2 at z
  have q0 : 0≤sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have mag : ε*deriv (deriv f) 0 ≤ sq v/8 := calc
    _ ≤ ε*(C*‖v‖^2) := mul_le_mul_of_nonneg_left z ep.le
    _ ≤ sq v/8 := by nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg ‖v‖),norm_sq_le v]
  have rx : (ε*deriv (deriv f) 0*a 0- ε*deriv f 0*(ε*deriv f 0))/(a 0)^2≤sq v/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right mag apos.le,sq_nonneg (ε*deriv f 0),
      mul_nonneg (mul_nonneg q0 apos.le) (show 0≤a 0-1/2 by linarith)]
  linarith

end AnalyticHalfspaceLaws
end

section
namespace AnalyticHalfspaceLaws
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

def law {d : ℕ} (f : Space d → ℝ) : Measure (Space d) := volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem law_int {d : ℕ} {f : Space d → ℝ} (fc : Continuous f) (nn : ∀ x, 0≤f x) (a : Space d → ℝ) :
    (∫ x, a x ∂law f) = ∫ x, a x*f x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae; filter_upwards with x
  rw [ENNReal.toReal_ofReal (nn _),smul_eq_mul,mul_comm]

theorem law_int_iff {d : ℕ} {f : Space d → ℝ} (fc : Continuous f) (nn : ∀ x, 0≤f x) (a : Space d → ℝ) :
    Integrable a (law f) ↔ Integrable (fun x => a x*f x) := by
  rw [law,integrable_withDensity_iff_integrable_smul' (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nn _),smul_eq_mul,mul_comm]

theorem law_prob {d : ℕ} {f : Space d → ℝ} (fi : Integrable f) (nn : ∀ x, 0≤f x) (mass : ∫ x, f x=1) :
    IsProbabilityMeasure (law f) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal fi (.of_forall nn),mass,ENNReal.ofReal_one]

theorem law_mass {d : ℕ} {f : Space d → ℝ} (fi : Integrable f) (nn : ∀ x,0≤f x) (S : Set (Space d)) (hs : MeasurableSet S) :
    (law f).real S = ∫ x in S,f x := by
  rw [measureReal_def,law,withDensity_apply _ hs,←ofReal_integral_eq_lintegral_ofReal fi.integrableOn (.of_forall nn),
    ENNReal.toReal_ofReal (integral_nonneg nn)]

theorem standard_mom_ref {d : ℕ} (j : Fin d → ℕ) :
    (∫ x, mono j x*standard d x) = ∫ x, mono j x ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  unfold mono standard
  simp_rw [←Finset.prod_mul_distrib]
  rw [integral_fin_nat_prod_volume_eq_prod (fun i : Fin d => fun t : ℝ => t ^ (j i)*gaussianPDFReal 0 1 t),
    integral_fin_nat_prod_eq_prod (fun i : Fin d => fun t : ℝ => t^(j i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  simp [smul_eq_mul,mul_comm]

theorem odd_zero {d : ℕ} (g : Space d → ℝ) (odd : ∀ x, g (-x) = -g x) : ∫ x, g x=0 := by
  have z := integral_neg_eq_self g volume
  simp_rw [odd,integral_neg] at z; linarith

theorem asymmetric_law {d : ℕ} {f u : Space d → ℝ} (fc : Continuous f) (fn : ∀ x,0≤f x)
    [IsProbabilityMeasure (law f)] (uc : Continuous u) (ctrl : Controlled u) (odd : ∀ x,u (-x)= -u x)
    (ne : ∃ x,u x ≠ 0) {ε : ℝ} (ep : 0<ε) (density : ∀ x,f x=standard d x*(1+ε*u x))
    (means : ∀ i : Fin d, Integrable (fun x : Space d => x i) (law f) ∧ (∫ x : Space d,x i ∂law f)=0) :
    ∀ c : Space d, (law f).map (fun x => (2:ℝ) • c-x) ≠ law f := by
  intro c inv
  have centre : c=0 := by
    funext i
    have z := congrArg (fun M : Measure (Space d) => ∫ x,x i ∂M) inv
    change (∫ x,x i ∂(law f).map (fun x => (2:ℝ) • c-x)) = _ at z
    rw [integral_map (by fun_prop) (continuous_apply i).aestronglyMeasurable] at z
    change (∫ x, 2*c i-x i ∂law f) = ∫ x,x i ∂law f at z
    rw [integral_sub (integrable_const _) (means i).1,integral_const,probReal_univ,one_smul,(means i).2] at z
    change c i=0; linarith
  subst c
  have pos : 0<∫ x, u x ∂law f := by
    have su : Integrable (fun x => standard d x*u x) := by simpa [mono] using multiplied_moment ctrl uc (fun _ => 0)
    have ss : Integrable (fun x => standard d x*(u x)^2) := by simpa [mono] using multiplied_moment (ctrl.pow 2) (uc.pow 2) (fun _ => 0)
    have sym : (∫ x,standard d x*u x)=0 := odd_zero _ (by intro x; simp [standard_even,odd])
    obtain ⟨x,ux⟩ := ne
    have sp : 0<∫ x,standard d x*(u x)^2 := integral_pos_of_integrable_nonneg_nonzero
      ((continuous_iff_continuousAt.mpr fun x => (standard_analytic d x).continuousAt).mul (uc.pow 2))
      ss (fun x => mul_nonneg (standard_pos d x).le (sq_nonneg _)) (mul_ne_zero (standard_pos d x).ne' (pow_ne_zero _ ux))
    rw [law_int fc fn]
    have e (x) : u x*f x=standard d x*u x+ε*(standard d x*(u x)^2) := by rw [density]; ring
    simp_rw [e]
    rw [integral_add su (ss.const_mul _),integral_const_mul,sym,zero_add]
    exact mul_pos ep sp
  have reflected := congrArg (fun M : Measure (Space d) => ∫ x,u x ∂M) inv
  change (∫ x, u x ∂(law f).map (fun x => (2:ℝ) • 0-x)) = _ at reflected
  rw [integral_map (by fun_prop) uc.aestronglyMeasurable] at reflected
  simp only [smul_zero,zero_sub,odd,integral_neg] at reflected
  linarith

end AnalyticHalfspaceLaws
end

section
namespace AnalyticHalfspaceLaws
open MeasureTheory Set ProbabilityTheory Real
open scoped Pointwise

/-- A strictly positive analytic probability density with the stated curvature bound
matches the standard Gaussian's moments and its masses in every cone, and its Borel
law has no center of symmetry. The curvature inequality is expressed as the second
derivative of log-density along an arbitrary line, the Hessian's quadratic form. -/
theorem analytic_gaussian_counterexample (d k : ℕ) (hd : 2≤d) (hk : 2≤k) :
    ∃ f : Space d → ℝ, (∀ x, 0<f x) ∧ (∀ x, AnalyticAt ℝ f x) ∧ IsProbabilityMeasure (law f) ∧
      (∀ x v : Space d, deriv (deriv (fun t : ℝ => log (f (x+t • v)))) 0 ≤ -(∑ i,(v i)^2)/2) ∧
      (∀ j : Fin d → ℕ, (∑ i,j i)≤k → Integrable (mono j) (law f) ∧
        (∫ x, mono j x ∂law f) = ∫ x,mono j x ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1)) ∧
      (∀ L : Space d →L[ℝ] ℝ, L≠0 → (law f).real (centralCut L)=1/2) ∧
      (∀ S : Set (Space d), MeasurableSet S → (2:ℝ) • S=S → (law f).real S=(law (standard d)).real S) ∧
      ∀ c : Space d, (law f).map (fun x => (2:ℝ) • c-x)≠law f := by
  obtain ⟨u,an,ctrl,odd,ne,mom,reg⟩ := selected_factor d k (by omega)
  obtain ⟨ε,ep,bracket,curv⟩ := log_curvature d u ctrl
  let f := fun x => standard d x*(1+ε*u x)
  have analytic (x) : AnalyticAt ℝ f x := (standard_analytic d x).mul (analyticAt_const.add (analyticAt_const.mul (an x)))
  have fc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (analytic x).continuousAt)
  have uc : Continuous u := continuous_iff_continuousAt.mpr (fun x => (an x).continuousAt)
  have pos (x) : 0<f x := mul_pos (standard_pos d x) (bracket x)
  have su : Integrable (fun x => standard d x*u x) := by simpa [mono] using multiplied_moment ctrl uc (fun _ => 0)
  have decomp (x) : f x=standard d x+ε*(standard d x*u x) := by unfold f; ring
  have fi : Integrable f := by
    simp_rw [show f = fun x => standard d x+ε*(standard d x*u x) from funext decomp]
    exact (standard_integrable d).add (su.const_mul _)
  have sumzero : (∫ x, standard d x*u x)=0 := by simpa [mono] using mom (fun _ => 0) (fun _ => Nat.zero_le _)
  have fp : ∫ x,f x=1 := by simp_rw [decomp]; rw [integral_add (standard_integrable d) (su.const_mul _),integral_const_mul,
    sumzero,standard_integrates]; ring
  haveI : IsProbabilityMeasure (law f) := law_prob fi (fun x => (pos x).le) fp
  have integr (j) : Integrable (mono j) (law f) := by
    apply (law_int_iff fc (fun x => (pos x).le) _).mpr
    apply ((standard_moment j).add ((multiplied_moment ctrl uc j).const_mul ε)).congr
    filter_upwards with x
    dsimp [f]; ring
  have equal (j) (e : ∀ i,j i≤k) : (∫ x,mono j x ∂law f) = ∫ x,mono j x*standard d x := by
    rw [law_int fc (fun x => (pos x).le)]
    have ex (x) : mono j x*f x=mono j x*standard d x+ε*(mono j x*(standard d x*u x)) := by rw [decomp]; ring
    simp_rw [ex]
    rw [integral_add (standard_moment j) ((multiplied_moment ctrl uc j).const_mul ε),integral_const_mul,mom j e,
      mul_zero,add_zero]
  have mass (S : Set (Space d)) (m : MeasurableSet S) (stable : (2:ℝ) • S=S) :
      (law f).real S = ∫ x in S,standard d x := by
    rw [law_mass fi (fun x => (pos x).le) S m]
    simp_rw [decomp]
    rw [integral_add (standard_integrable d).integrableOn (su.integrableOn.const_mul _),integral_const_mul,
      reg S stable,mul_zero,add_zero]
  refine ⟨f,pos,analytic,inferInstance,curv,fun j deg => ⟨integr j,(equal j (fun i =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (j i)) (Finset.mem_univ i)).trans deg)).trans (standard_mom_ref _)⟩,
    fun L nz => (mass _ (centralCut_meas L) (centralCut_invariant L)).trans (standard_cut L nz),
    fun S ms st => (mass S ms st).trans (law_mass (standard_integrable d) (fun x => (standard_pos d x).le) S ms).symm,?_⟩
  apply asymmetric_law fc (fun x => (pos x).le) uc ctrl odd ne ep (fun _ => rfl)
  intro i
  let e : Fin d → ℕ := fun j => if i=j then 1 else 0
  have coord (x : Space d) : mono e x=x i := by
    classical
    unfold mono
    rw [Finset.prod_eq_single i]
    · simp [e]
    · intro j _ ne; simp [e,Ne.symm ne]
    · simp
  have bound (j) : e j≤k := by dsimp [e]; split <;> omega
  have eq := equal e bound
  simp_rw [coord] at eq
  exact ⟨by simpa only [show mono e = fun x => x i from funext coord] using integr e,
    eq.trans (odd_zero _ (by intro x; simp [standard_even]))⟩

end AnalyticHalfspaceLaws
end
