module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace DirectionalQuantileHull
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace Pointwise

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Direction (d : ℕ) := {u : Space d // ‖u‖ = 1}

def cut {d : ℕ} (u : Direction d) (t : ℝ) : Set (Space d) := {x | ⟪u.val,x⟫ ≤ t}

def quantileBody {d : ℕ} (q : Direction d → ℝ → ℝ) (n : ℕ) : Set (Space d) :=
  ⋂ u, cut u (q u (1/n))

def hull {d n : ℕ} (x : Fin n → Space d) := convexHull ℝ (range x)

def success {d : ℕ} (K : Set (Space d)) (ε : ℝ) (n : ℕ) : Set (Fin n → Space d) :=
  {x | ((1-ε) • K) ⊆ hull x ∧ hull x ⊆ (1+ε) • K}

abbrev iid {d : ℕ} (μ : Measure (Space d)) (n : ℕ) : Measure (Fin n → Space d) :=
  Measure.pi fun _ => μ

private lemma cut_meas {d : ℕ} (u : Direction d) (t : ℝ) : MeasurableSet (cut u t) :=
  measurableSet_le (innerSL ℝ u.val).continuous.measurable measurable_const

private lemma median {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (ac : μ ≪ volume) (u : Direction d) : μ.real (cut u 0) = 1/2 := by
  let L := (innerSL ℝ u.val).toLinearMap
  have hp : L.ker ≠ ⊤ := by
    intro e
    have hh : u.val ∈ L.ker := e ▸ Submodule.mem_top
    have hz : ⟪u.val,u.val⟫ = 0 := hh
    rw [real_inner_self_eq_norm_sq,u.property] at hz
    norm_num at hz
  have null : μ {x : Space d | ⟪u.val,x⟫ = 0} = 0 :=
    ac (Measure.addHaar_submodule volume L.ker hp)
  have hneg : μ.real (-cut u 0) = μ.real (cut u 0) :=
    congrArg ENNReal.toReal (μ.measure_neg (cut u 0))
  have away : ∀ᵐ x ∂μ, ⟪u.val,x⟫ ≠ 0 := by
    rw [ae_iff]
    simpa using null
  have eq : μ.real (-cut u 0) = μ.real (cut u 0)ᶜ := by
    apply measureReal_congr
    filter_upwards [away] with x hx
    apply propext
    change (⟪u.val,-x⟫ ≤ 0) ↔ ¬ ⟪u.val,x⟫ ≤ 0
    rw [inner_neg_right]
    grind
  rw [measureReal_compl (cut_meas _ _),probReal_univ] at eq
  linarith

private def below {d n : ℕ} (u : Direction d) (t : ℝ) : Set (Fin n → Space d) :=
  univ.pi fun _ => cut u t

private lemma below_iff {d n : ℕ} {u : Direction d} {t : ℝ} {x : Fin n → Space d} :
    x ∈ below u t ↔ ∀ i, ⟪u.val,x i⟫ ≤ t := by simp [below,Set.mem_pi,cut]

private lemma below_prob {d n : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (u : Direction d) (t : ℝ) :
    (iid μ n).real (below u t) = (μ.real (cut u t)) ^ n := by
  simp [iid,below,Measure.real,Measure.pi_pi,ENNReal.toReal_pow]

private lemma below_meas {d n : ℕ} (u : Direction d) (t : ℝ) :
    MeasurableSet (below (n:=n) u t) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => cut_meas _ _

private lemma exists_good {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {A G : Set Ω} (h : ν.real Aᶜ < ν.real G) : ∃ x ∈ G, x ∈ A := by
  by_contra! neg
  exact h.not_ge (measureReal_mono fun x hx => neg x hx)

private lemma cdf_tendsto (a : ℝ) :
    Tendsto (fun n : ℕ => (1-a/n)^n) atTop (𝓝 (Real.exp (-a))) := by
  simpa only [neg_div,sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-a)

/-- If the observed convex hull concentrates between the two dilates, every
fixed pair of scaled directional quantiles has ratio converging uniformly to one. -/
theorem quantile_ratio_necessary {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (ac : μ ≪ volume) (q : Direction d → ℝ → ℝ)
    (quant : ∀ u p, 0 < p → p < 1 → μ.real (cut u (q u p)) = 1-p)
    (concentrates : ∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto
      (fun n => (iid μ n).real (success (quantileBody q n) δ n)) atTop (𝓝 1)) :
    ∀ a b : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ u, |q u (a/n) / q u (b/n) - 1| < ε := by
  intro a b ha hab ε he
  have hb := ha.trans hab
  let δ := ε / (4+2*ε)
  have hd : 0 < δ := div_pos he (by positivity)
  have hd1 : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have target : (1+δ)/(1-δ) < 1+ε := by
    apply (div_lt_iff₀ (by linarith : 0 < 1-δ)).mpr
    dsimp [δ]
    field_simp
    nlinarith
  have high := (cdf_tendsto a).eventually_lt (concentrates δ hd hd1)
    (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ha))
  have low := (tendsto_const_nhds.sub (cdf_tendsto b)).eventually_lt (concentrates δ hd hd1)
    (by linarith [Real.exp_pos (-b)] : 1-Real.exp (-b) < 1)
  have nlarge : ∀ᶠ n : ℕ in atTop, 2*b < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [nlarge,high,low] with n hn hhi hlo
  intro u
  have npos : (0:ℝ) < n := by linarith
  have pab := (div_lt_div_iff_of_pos_right npos).mpr hab
  have pa := div_pos ha npos
  have pb := div_pos hb npos
  have pbhalf : b/n < 1/2 := (div_lt_iff₀ npos).mpr (by linarith)
  have pb1 : b/n < 1 := by linarith
  have qa := quant u (a/n) pa (pab.trans pb1)
  have qb := quant u (b/n) pb pb1
  have monoCut {s t : ℝ} (h : s ≤ t) : cut u s ⊆ cut u t :=
    fun _ hx => le_trans hx h
  have qbpos : 0 < q u (b/n) := by
    by_contra! h
    have hm := measureReal_mono (μ:=μ) (monoCut h)
    rw [qb,median μ ac u] at hm
    linarith
  have qab : q u (b/n) ≤ q u (a/n) := by
    by_contra! h
    have hm := measureReal_mono (μ:=μ) (monoCut h.le)
    linarith
  let K := quantileBody q n
  let G := success K δ n
  have pga : (iid μ n).real (below u (q u (a/n))) < (iid μ n).real G := by
    rw [below_prob,qa]
    exact hhi
  have pgb : (iid μ n).real (below u (q u (b/n)))ᶜ < (iid μ n).real G := by
    rw [measureReal_compl (below_meas _ _),probReal_univ,below_prob,qb]
    exact hlo
  obtain ⟨small,hs,hsmall⟩ := exists_good pgb
  obtain ⟨big,hg,hbig⟩ := exists_good (A:=(below u (q u (a/n)))ᶜ) (by simpa using pga)
  have smallHull : hull small ⊆ cut u (q u (b/n)) :=
    convexHull_min (forall_mem_range.mpr (below_iff.mp hsmall))
      ((convex_Iic _).linear_preimage (innerSL ℝ u.val).toLinearMap)
  change ¬ big ∈ below u (q u (a/n)) at hbig
  rw [below_iff] at hbig
  push Not at hbig
  obtain ⟨j,hj⟩ := hbig
  obtain ⟨w,hw,ew⟩ := hg.2 (subset_convexHull ℝ _ (mem_range_self j))
  have lw := smallHull (hs.1 (Set.smul_mem_smul_set (a:=1-δ) hw))
  change ⟪u.val,(1-δ) • w⟫ ≤ q u (b/n) at lw
  rw [real_inner_smul_right] at lw
  rw [← ew,real_inner_smul_right] at hj
  have bound := mul_le_mul_of_nonneg_left lw (show 0 ≤ 1+δ by linarith)
  have strict := mul_lt_mul_of_pos_left hj (show 0 < 1-δ by linarith)
  have up : q u (a/n) / q u (b/n) < (1+δ)/(1-δ) := by
    apply (div_lt_div_iff₀ qbpos (by linarith : 0 < 1-δ)).mpr
    nlinarith only [bound,strict]
  rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div qbpos).mpr qab))]
  linarith

end DirectionalQuantileHull
