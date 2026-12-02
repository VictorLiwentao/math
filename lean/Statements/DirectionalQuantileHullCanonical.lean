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
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Probability.CDF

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

noncomputable section
namespace DirectionalQuantileHull
open Set Matrix Metric

/-- The columns are chosen normalized directions. -/
def frame {d : ℕ} {I : Type*} (a : I → Fin d → ℝ) (w : Fin d → I) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => a (w j) i

private lemma coordinate_frame {d : ℕ} {I : Type*} (a : I → Fin d → ℝ) {C : ℝ}
    (bounded : ∀ u i, |a u i| ≤ C) (spans : ∃ w, (frame a w).det ≠ 0) :
    ∃ w : Fin d → I, ∃ c : I → Fin d → ℝ, (∀ u i, |c u i| ≤ 2) ∧
      ∀ u, frame a w *ᵥ c u = a u := by
  classical
  let D := Set.range (fun w : Fin d → I => |(frame a w).det|)
  obtain ⟨w₀,hn⟩ := spans
  have bound : BddAbove D := by
    refine ⟨(Fintype.card (Fin d)).factorial • C ^ Fintype.card (Fin d),?_⟩
    rintro _ ⟨w,rfl⟩
    exact Matrix.det_le (abv:=AbsoluteValue.abs) (fun i j => bounded (w j) i)
  have pos : 0 < sSup D := (abs_pos.mpr hn).trans_le (le_csSup bound (mem_range_self w₀))
  obtain ⟨_,⟨w,rfl⟩,large⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨_,mem_range_self w₀⟩)
    (by linarith : sSup D / 2 < sSup D)
  let A := frame a w
  have nz : A.det ≠ 0 := abs_pos.mp ((by linarith : 0 < sSup D/2).trans large)
  let c (u : I) := A.det⁻¹ • A.cramer (a u)
  refine ⟨w,c,?_,?_⟩
  · intro u i
    have update : A.updateCol i (a u) = frame a (Function.update w i u) := by
      ext j k
      by_cases h : k=i <;> simp [A,frame,Matrix.updateCol,Function.update,h]
    have ub : |(A.updateCol i (a u)).det| ≤ sSup D := update ▸ le_csSup bound (mem_range_self _)
    change |A.det⁻¹ * A.cramer (a u) i| ≤ 2
    rw [Matrix.cramer_apply,abs_mul,abs_inv,← div_eq_inv_mul]
    apply (div_le_iff₀ (abs_pos.mpr nz)).mpr
    change sSup D/2 < |A.det| at large
    linarith
  · intro u
    change A *ᵥ (A.det⁻¹ • A.cramer (a u)) = a u
    rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ nz,one_smul]

/-- A uniformly bounded number of directions suffices to approximate every normalized
direction when evaluated on points obeying the test inequalities. The bound depends
only on the dimension and accuracy, even when the shapes change with the sample size. -/
theorem finite_direction_tests (d : ℕ) (I : Type*) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ (a : I → Fin d → ℝ) (op : I → I), (∀ u, a (op u) = -a u) →
      (∃ C : ℝ, ∀ u i, |a u i| ≤ C) → (∃ w, (frame a w).det ≠ 0) →
      ∃ T : Finset I, T.card ≤ M ∧ ∀ u, ∃ v ∈ T, ∀ x : Fin d → ℝ,
        (∀ t ∈ T, a t ⬝ᵥ x ≤ 2) → |a u ⬝ᵥ x - a v ⬝ᵥ x| ≤ ε := by
  classical
  let η := ε/(4*((d:ℝ)+1))
  have heta : 0 < η := div_pos he (by positivity)
  obtain ⟨N,_,hn,cover⟩ := (isCompact_closedBall (0 : Fin d → ℝ) 2).finite_cover_balls heta
  refine ⟨hn.toFinset.card+2*d,?_⟩
  rintro a op opp ⟨C,cb⟩ spans
  obtain ⟨w,c,small,rep⟩ := coordinate_frame a cb spans
  have near (u) : ∃ b ∈ N, dist (c u) b < η := by
    have hc : c u ∈ closedBall (0 : Fin d → ℝ) 2 := by
      change dist (c u) 0 ≤ 2
      apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)).mpr
      intro i
      simpa [Real.dist_eq] using small u i
    simpa only [mem_iUnion,exists_prop,Metric.mem_ball] using cover hc
  let cells := hn.toFinset.filter fun b => ∃ u, dist (c u) b < η
  let repr (b : cells) : I := Classical.choose (Finset.mem_filter.mp b.property).2
  have close (b : cells) : dist (c (repr b)) b < η := Classical.choose_spec (Finset.mem_filter.mp b.property).2
  let representatives := Finset.univ.image repr
  let axes := Finset.univ.image w
  let T := representatives ∪ (axes ∪ axes.image op)
  refine ⟨T,?_,?_⟩
  · have hsize : representatives.card ≤ cells.card := by
      exact (Finset.card_image_le.trans (by simp))
    have haxes : axes.card ≤ d := Finset.card_image_le.trans (by simp)
    have hc := Finset.card_filter_le hn.toFinset (fun b => ∃ u, dist (c u) b < η)
    change cells.card ≤ hn.toFinset.card at hc
    have hr := Finset.card_union_le representatives (axes ∪ axes.image op)
    have ha := Finset.card_union_le axes (axes.image op)
    have ho : (axes.image op).card ≤ axes.card := Finset.card_image_le
    dsimp only [T]
    omega
  · intro u
    obtain ⟨b,hb,hb'⟩ := near u
    let k : cells := ⟨b,Finset.mem_filter.mpr ⟨hn.mem_toFinset.mpr hb,⟨u,hb'⟩⟩⟩
    refine ⟨repr k,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩),?_⟩
    intro x good
    have ha (i : Fin d) : |a (w i) ⬝ᵥ x| ≤ 2 := by
      have hi : w i ∈ axes := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have lo := good (op (w i)) (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem op hi)))
      rw [opp,neg_dotProduct] at lo
      exact abs_le.mpr ⟨by linarith,good _ (Finset.mem_union_right _ (Finset.mem_union_left _ hi))⟩
    have distuv : dist (c u) (c (repr k)) ≤ 2*η := by
      have h := dist_triangle (c u) b (c (repr k))
      have h' := close k
      change dist (c (repr k)) b < η at h'
      rw [dist_comm b] at h
      linarith
    have hc (i : Fin d) : |c u i-c (repr k) i| ≤ 2*η :=
      (dist_le_pi_dist (c u) (c (repr k)) i).trans distuv
    let A := frame a w
    have value (v) : a v ⬝ᵥ x = c v ⬝ᵥ (Aᵀ *ᵥ x) := by
      rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm,rep]
    rw [value u,value (repr k),← sub_dotProduct]
    calc
      _ ≤ ∑ i, |(c u-c (repr k)) i * (Aᵀ *ᵥ x) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (2*η)*2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hc i) (ha i) (abs_nonneg _) (by positivity)
      _ ≤ ε := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        dsimp [η]
        field_simp
        nlinarith

end DirectionalQuantileHull

noncomputable section
namespace DirectionalQuantileHull
open Set Filter Topology MeasureTheory Matrix Metric
open scoped Pointwise RealInnerProductSpace

def opposite {d : ℕ} (u : Direction d) : Direction d := ⟨-u.val,by simp [u.property]⟩

private lemma cdf_strict {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (u : Direction d) : StrictMono (fun t => μ.real (cut u t)) := by
  intro s t st
  let slab := (innerSL ℝ u.val) ⁻¹' Ioo s t
  have ho : IsOpen slab := isOpen_Ioo.preimage (innerSL ℝ u.val).continuous
  have non : slab.Nonempty := by
    obtain ⟨m,hm,hm'⟩ := exists_between st
    refine ⟨m • u.val,?_⟩
    change ⟪u.val,m • u.val⟫ ∈ Ioo s t
    simpa [real_inner_smul_right,real_inner_self_eq_norm_sq,u.property] using And.intro hm hm'
  have pos : 0 < μ.real slab := ENNReal.toReal_pos (ho.measure_pos μ non).ne' (measure_ne_top _ _)
  have disj : Disjoint (cut u s) slab := disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁
  have sub : cut u s ∪ slab ⊆ cut u t := by rintro x (hx|hx); exact hx.trans st.le; exact hx.2.le
  have h := measureReal_mono (μ:=μ) sub
  rw [measureReal_union disj ho.measurableSet] at h
  linarith

theorem quantile_opposite {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] [μ.IsNegInvariant] (q : Direction d → ℝ → ℝ)
    (quant : ∀ u p, 0 < p → p < 1 → μ.real (cut u (q u p)) = 1-p)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (u : Direction d) :
    q (opposite u) p = q u p := by
  have equal (t : ℝ) : cut (opposite u) t = -cut u t := by
    ext x
    change ⟪-u.val,x⟫ ≤ t ↔ ⟪u.val,-x⟫ ≤ t
    rw [inner_neg_left,inner_neg_right]
  have mass := quant (opposite u) p hp hp'
  rw [equal] at mass
  have symm (t : ℝ) : μ.real (-cut u t) = μ.real (cut u t) :=
    congrArg ENNReal.toReal (μ.measure_neg _)
  exact (cdf_strict μ u).injective (by rwa [← symm,quant u p hp hp'] )

/-- Every unit-direction quantile at level 1/n is bounded below by one once n
is large. A finite sphere cover supplies caps of uniformly positive probability. -/
theorem eventually_positive_quantiles {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (q : Direction d → ℝ → ℝ)
    (quant : ∀ u p, 0 < p → p < 1 → μ.real (cut u (q u p)) = 1-p) :
    ∀ᶠ n : ℕ in atTop, ∀ u, 1 ≤ q u (1/n) := by
  classical
  obtain ⟨F,hF,hfin,cover⟩ := (isCompact_sphere (0 : Space d) 1).finite_cover_balls
    (by norm_num : (0:ℝ)<1/4)
  let A (w : Space d) := ball ((4:ℝ) • w) 1
  have positive (w) : 0 < μ.real (A w) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)).ne' (measure_ne_top _ _)
  have limit : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have cutoff : ∀ᶠ n : ℕ in atTop, ∀ w ∈ F, 1/(n:ℝ) < μ.real (A w) :=
    (hfin.eventually_all).mpr fun w _ => limit.eventually_lt tendsto_const_nhds (positive w)
  filter_upwards [cutoff,eventually_gt_atTop 1] with n hn hn1 u
  have nn : (1:ℝ) < n := by exact_mod_cast hn1
  have np : (0:ℝ)<n := by linarith
  have p := one_div_pos.mpr np
  have p' := (div_lt_one np).mpr nn
  have hu : u.val ∈ sphere (0:Space d) 1 := by simp [u.property]
  obtain ⟨w,hw,near⟩ : ∃ w ∈ F, dist u.val w < 1/4 := by
    simpa only [mem_iUnion,exists_prop,mem_ball] using cover hu
  have wc : (3:ℝ)/4 < ⟪u.val,w⟫ := by
    have dual := real_inner_le_norm u.val (u.val-w)
    rw [inner_sub_right,real_inner_self_eq_norm_sq,u.property,one_mul,← dist_eq_norm] at dual
    linarith
  have inside (x : Space d) (hx : x ∈ A w) : 1 < ⟪u.val,x⟫ := by
    have dual := real_inner_le_norm u.val ((4:ℝ) • w - x)
    rw [inner_sub_right,real_inner_smul_right,u.property,one_mul,← dist_eq_norm,dist_comm] at dual
    change dist x ((4:ℝ) • w) < 1 at hx
    linarith
  by_contra! fail
  have incl : A w ⊆ (cut u (q u (1/n)))ᶜ := fun x h => (fail.trans (inside x h)).not_ge
  have m := measureReal_mono (μ:=μ) incl
  have ms : MeasurableSet (cut u (q u (1/n))) := measurableSet_le
    (innerSL ℝ u.val).continuous.measurable measurable_const
  rw [measureReal_compl ms,probReal_univ,quant _ _ p p'] at m
  linarith only [hn w hw,m]

def normDirection {d : ℕ} (t : Direction d → ℝ) (u : Direction d) : Fin d → ℝ :=
  fun i => u.val i / t u

lemma normDirection_value {d : ℕ} (t : Direction d → ℝ) (u : Direction d) (x : Space d) :
    normDirection t u ⬝ᵥ x.ofLp = ⟪u.val,x⟫ / t u := by
  simp [normDirection,dotProduct,PiLp.inner_apply,Finset.sum_div,mul_div_assoc,mul_comm]

lemma normDirection_tests {d : ℕ} {t : Direction d → ℝ} (pos : ∀ u, 1 ≤ t u)
    (symm : ∀ u, t (opposite u) = t u) :
    (∀ u, normDirection t (opposite u) = -normDirection t u) ∧
    (∃ C : ℝ, ∀ u i, |normDirection t u i| ≤ C) ∧
    ∃ w, (frame (normDirection t) w).det ≠ 0 := by
  refine ⟨?_,⟨1,?_⟩,?_⟩
  · intro u
    funext i
    change ((-u.val) i / t (opposite u)) = -(u.val i / t u)
    rw [symm]
    exact neg_div _ _
  · intro u i
    have hat : |u.val i| ≤ 1 := (PiLp.norm_apply_le u.val i).trans_eq u.property
    have ht : 0 < t u := zero_lt_one.trans_le (pos u)
    rw [normDirection,abs_div,abs_of_pos ht]
    exact (div_le_one ht).mpr (hat.trans (pos u))
  · let e (i : Fin d) : Direction d := ⟨EuclideanSpace.single i 1,by simp⟩
    refine ⟨e,?_⟩
    have eq : frame (normDirection t) e = Matrix.diagonal (fun i => (t (e i))⁻¹) := by
      ext i j
      by_cases h : i=j
      · subst j; simp [frame,normDirection,e]
      · simp [frame,normDirection,e,Matrix.diagonal,h]
    rw [eq,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (zero_lt_one.trans_le (pos (e i))).ne'

end DirectionalQuantileHull

noncomputable section
namespace DirectionalQuantileHull
open MeasureTheory Set Filter Topology Matrix
open scoped Pointwise RealInnerProductSpace

def allBelow {d n : ℕ} (u : Direction d) (s : ℝ) : Set (Fin n → Space d) :=
  univ.pi fun _ => cut u s

lemma allBelow_iff {d n : ℕ} {x : Fin n → Space d} {u : Direction d} {s : ℝ} :
    x ∈ allBelow u s ↔ ∀ j, ⟪u.val,x j⟫ ≤ s := by simp [allBelow,Set.mem_pi,cut]

private lemma allBelow_meas {d n : ℕ} (u : Direction d) (s : ℝ) : MeasurableSet (allBelow (n:=n) u s) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_le
    (innerSL ℝ u.val).continuous.measurable measurable_const

private lemma allBelow_prob {d n : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (u : Direction d) (s : ℝ) : (iid μ n).real (allBelow u s) = (μ.real (cut u s))^n := by
  simp [iid,allBelow,Measure.real,Measure.pi_pi]

/-- Failure of the two tests in a finite direction family is bounded by the sum
of the explicit iid order-statistic tails. -/
theorem finite_test_prob {d n : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (G : Set (Fin n → Space d)) (T : Finset (Direction d)) (hi lo : Direction d → ℝ)
    (α β : ℝ) (upper : ∀ u, μ.real (cut u (hi u)) = α)
    (lower : ∀ u, μ.real (cut u (lo u)) = β)
    (good : ∀ x, (∀ u ∈ T, x ∈ allBelow u (hi u) ∧ x ∉ allBelow u (lo u)) → x ∈ G) :
    1-T.card*((1-α^n)+β^n) ≤ (iid μ n).real G := by
  classical
  let bad (u : Direction d) := (allBelow (n:=n) u (hi u))ᶜ ∪ allBelow u (lo u)
  let B := ⋃ u ∈ T, bad u
  have mb : MeasurableSet B := T.measurableSet_biUnion fun u _ =>
    (allBelow_meas _ _).compl.union (allBelow_meas _ _)
  have sub : Bᶜ ⊆ G := by
    intro x hx
    apply good x
    intro u hu
    have nb : x ∉ bad u := fun h => hx (mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,h⟩⟩)
    simpa [bad] using nb
  have m := measureReal_mono (μ:=iid μ n) sub
  rw [measureReal_compl mb,probReal_univ] at m
  have bound (u) : (iid μ n).real (bad u) ≤ (1-α^n)+β^n := by
    have hu := measureReal_union_le (μ:=iid μ n) (allBelow u (hi u))ᶜ (allBelow u (lo u))
    rwa [measureReal_compl (allBelow_meas _ _),probReal_univ,allBelow_prob,allBelow_prob,upper,lower] at hu
  have union : (iid μ n).real B ≤ T.card*((1-α^n)+β^n) := calc
    _ ≤ ∑ u ∈ T, (iid μ n).real (bad u) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ T, ((1-α^n)+β^n) := Finset.sum_le_sum fun u _ => bound u
    _ = _ := by simp [mul_add]
  linarith

/-- Extending upper and lower support tests to all directions gives the two
actual set inclusions. Separation supplies a witness direction if the inner
dilate is missed by the sampled hull. -/
private lemma success_of_support {d n : ℕ} (hn : 0 < n) (q : Direction d → ℝ → ℝ)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) (x : Fin n → Space d)
    (hi : ∀ u j, ⟪u.val,x j⟫ ≤ (1+δ)*q u (1/n))
    (lo : ∀ u, ∃ j, (1-δ)*q u (1/n) ≤ ⟪u.val,x j⟫) :
    x ∈ success (quantileBody q n) δ n := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    by_contra no
    obtain ⟨f,b,small,big⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range x))
      ((finite_range x).isClosed_convexHull ℝ) no
    let v := (InnerProductSpace.toDual ℝ (Space d)).symm f
    have eval (s : Space d) : ⟪v,s⟫ = f s := InnerProductSpace.toDual_symm_apply
    have vne : v ≠ 0 := by
      intro e
      let i : Fin n := ⟨0,hn⟩
      have l := eval (x i)
      have r := eval ((1-δ) • z)
      rw [e,inner_zero_left] at l r
      linarith only [l,r,small (x i) (subset_convexHull _ _ (mem_range_self i)),big]
    have vp := norm_pos_iff.mpr vne
    let u : Direction d := ⟨‖v‖⁻¹ • v,by simp [norm_smul,vp.ne']⟩
    have scaled (s : Space d) : ⟪u.val,s⟫ = ‖v‖⁻¹ * f s := by
      change ⟪‖v‖⁻¹ • v,s⟫ = _
      rw [real_inner_smul_left,eval]
    have yz : ⟪u.val,z⟫ ≤ q u (1/n) := mem_iInter.mp hz u
    obtain ⟨i,hit⟩ := lo u
    have order : ⟪u.val,(1-δ) • z⟫ ≤ ⟪u.val,x i⟫ := by
      rw [real_inner_smul_right]
      exact (mul_le_mul_of_nonneg_left yz (by linarith)).trans hit
    rw [scaled,scaled,mul_le_mul_iff_right₀ (inv_pos.mpr vp)] at order
    exact (not_lt_of_ge order) ((small _ (subset_convexHull _ _ (mem_range_self i))).trans big)
  · intro y hy
    have rate : 0 < 1+δ := by linarith
    refine ⟨(1+δ)⁻¹ • y,mem_iInter.mpr fun u => ?_,by simp only [smul_smul,mul_inv_cancel₀ rate.ne',one_smul]⟩
    have hcut : hull x ⊆ cut u ((1+δ)*q u (1/n)) :=
      convexHull_min (forall_mem_range.mpr (hi u)) ((convex_Iic _).linear_preimage (innerSL ℝ u.val).toLinearMap)
    change ⟪u.val,(1+δ)⁻¹ • y⟫ ≤ _
    rw [real_inner_smul_right,← div_eq_inv_mul,div_le_iff₀ rate,mul_comm]
    exact hcut hy

theorem uniform_test_bound (d : ℕ) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ M : ℕ, ∀ (q : Direction d → ℝ → ℝ) (n : ℕ), 0 < n →
      (∀ u, 1 ≤ q u (1/n)) → (∀ u, q (opposite u) (1/n) = q u (1/n)) →
      ∃ T : Finset (Direction d), T.card ≤ M ∧
        ∀ x : Fin n → Space d,
          (∀ u ∈ T, (∀ j, ⟪u.val,x j⟫ ≤ (1+δ/2)*q u (1/n)) ∧
            ∃ j, (1-δ/2)*q u (1/n) ≤ ⟪u.val,x j⟫) →
          x ∈ success (quantileBody q n) δ n := by
  obtain ⟨M,hM⟩ := finite_direction_tests d (Direction d) (δ/2) (by positivity)
  refine ⟨M,?_⟩
  intro q n hn pos symm
  let t (u : Direction d) := q u (1/n)
  obtain ⟨hopp,bound,spans⟩ := normDirection_tests (t:=t) pos symm
  obtain ⟨T,hT,test⟩ := hM (normDirection t) opposite hopp bound spans
  refine ⟨T,hT,?_⟩
  intro x good
  have tp (u) : 0<t u := zero_lt_one.trans_le (pos u)
  have allhi (u) (hu : u ∈ T) (j) : normDirection t u ⬝ᵥ (x j).ofLp ≤ 1+δ/2 :=
    (normDirection_value t u (x j)).trans_le ((div_le_iff₀ (tp u)).mpr ((good _ hu).1 j))
  have allbound (j) (u) (hu : u ∈ T) : normDirection t u ⬝ᵥ (x j).ofLp ≤ 2 :=
    (allhi _ hu j).trans (by linarith)
  apply success_of_support hn q δ hd hd' x
  · intro u j
    obtain ⟨v,hv,near⟩ := test u
    have hi := allhi v hv j
    have hc := (abs_le.mp (near _ (allbound j))).2
    have h : normDirection t u ⬝ᵥ (x j).ofLp ≤ 1+δ := by linarith
    rw [normDirection_value] at h
    exact (div_le_iff₀ (tp u)).mp h
  · intro u
    obtain ⟨v,hv,near⟩ := test u
    obtain ⟨j,hj⟩ := (good _ hv).2
    have lo : 1-δ/2 ≤ normDirection t v ⬝ᵥ (x j).ofLp := by
      rw [normDirection_value,le_div_iff₀ (tp _)]
      exact hj
    have hc := (abs_le.mp (near _ (allbound j))).1
    have h : 1-δ ≤ normDirection t u ⬝ᵥ (x j).ofLp := by linarith
    rw [normDirection_value] at h
    exact ⟨j,(le_div_iff₀ (tp u)).mp h⟩

end DirectionalQuantileHull

noncomputable section
namespace DirectionalQuantileHull
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

private lemma cdf_limit (c : ℝ) :
    Tendsto (fun n : ℕ => (1-c/n)^n) atTop (𝓝 (Real.exp (-c))) := by
  simpa only [neg_div,sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-c)

private lemma choose_tails (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      M*((1-Real.exp (-a))+Real.exp (-b)) < ε := by
  have invLim : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have large := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small := Real.continuous_exp.continuousAt.tendsto.comp invLim.neg
  have bound := (((tendsto_const_nhds (x:=(1:ℝ))).sub small).add large).const_mul (M:ℝ)
  have bound' : Tendsto (fun k : ℕ => (M:ℝ)*((1-Real.exp (-(1/(k:ℝ))))+Real.exp (-(k:ℝ))))
      atTop (𝓝 0) := by simpa [Function.comp_def] using bound
  obtain ⟨k,hk,hlim⟩ := ((eventually_gt_atTop 1).and
    (bound'.eventually_lt tendsto_const_nhds hε)).exists
  have hk' : (1:ℝ)<k := by exact_mod_cast hk
  have kp := zero_lt_one.trans hk'
  exact ⟨1/k,k,one_div_pos.mpr kp,(div_lt_one kp).mpr hk',hk',hlim⟩

/-- Uniform relative concentration of every fixed pair of directional quantiles
implies simultaneous two-sided containment of the entire sample hull. -/
theorem quantile_ratio_sufficient {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] [μ.IsNegInvariant] (q : Direction d → ℝ → ℝ)
    (quant : ∀ u p, 0 < p → p < 1 → μ.real (cut u (q u p)) = 1-p)
    (ratio : ∀ a b : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ u, |q u (a/n) / q u (b/n) - 1| < ε) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto
      (fun n => (iid μ n).real (success (quantileBody q n) δ n)) atTop (𝓝 1) := by
  intro δ hδ hδ'
  obtain ⟨M,tests⟩ := uniform_test_bound d δ hδ hδ'
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a,b,ha,ha',hb,chosen⟩ := choose_tails M ε hε
  have hdn : 0 < δ/2 := by positivity
  have r1 := ratio a 1 ha ha' (δ/2) hdn
  have r2 := ratio 1 b zero_lt_one hb (δ/2) hdn
  have limits := (((tendsto_const_nhds (x:=(1:ℝ))).sub (cdf_limit a)).add (cdf_limit b)).const_mul (M:ℝ)
  have err : ∀ᶠ n : ℕ in atTop, (M:ℝ)*((1-(1-a/n)^n)+(1-b/n)^n) < ε :=
    limits.eventually_lt tendsto_const_nhds chosen
  have big : ∀ᶠ n : ℕ in atTop, b < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)
  filter_upwards [big,err,r1,r2,eventually_positive_quantiles μ q quant] with n hn herr rlo rhi pos
  have npos : (0:ℝ) < n := by linarith
  have nh : 0 < n := by exact_mod_cast npos
  have bpos : 0 < b := by linarith
  have pa := div_pos ha npos
  have pa' := (div_lt_one npos).mpr (by linarith : a < n)
  have pb := div_pos bpos npos
  have pb' := (div_lt_one npos).mpr hn
  have hn' := (div_lt_one npos).mpr (by linarith : (1:ℝ)<n)
  have sym := quantile_opposite μ q quant (one_div_pos.mpr npos) hn'
  obtain ⟨T,hT,control⟩ := tests q n nh pos sym
  let G := success (quantileBody q n) δ n
  have good (x : Fin n → Space d)
      (h : ∀ u ∈ T, x ∈ allBelow u (q u (a/n)) ∧ x ∉ allBelow u (q u (b/n))) : x ∈ G := by
    apply control x
    intro u hu
    have rel₁ := abs_lt.mp (rlo u)
    have rel₂ := abs_lt.mp (rhi u)
    have tpos := zero_lt_one.trans_le (pos u)
    have upper : q u (a/n) ≤ (1+δ/2)*q u (1/n) :=
      (div_le_iff₀ tpos).mp (by linarith only [rel₁.2])
    have rb : 0 < q u (1/n) / q u (b/n) := by linarith only [rel₂.1,hδ']
    have qbpos : 0 < q u (b/n) := by
      by_contra! hnq
      exact rb.not_ge (div_nonpos_of_nonneg_of_nonpos tpos.le hnq)
    have rel := (div_lt_iff₀ qbpos).mp (by linarith only [rel₂.2] : q u (1/n)/q u (b/n) < 1+δ/2)
    have lower : (1-δ/2)*q u (1/n) ≤ q u (b/n) := by
      have b₁ := mul_le_mul_of_nonneg_left rel.le (show 0≤1-δ/2 by linarith)
      have b₂ := mul_nonneg (sq_nonneg (δ/2)) qbpos.le
      nlinarith only [b₁,b₂]
    obtain ⟨hi,lo⟩ := h u hu
    rw [allBelow_iff] at hi lo
    push Not at lo
    obtain ⟨j,hj⟩ := lo
    exact ⟨fun j => (hi j).trans upper,⟨j,lower.trans hj.le⟩⟩
  have lower := finite_test_prob μ G T (fun u => q u (a/n)) (fun u => q u (b/n))
    (1-a/n) (1-b/n) (fun u => quant u _ pa pa') (fun u => quant u _ pb pb') good
  have one : (iid μ n).real G ≤ 1 := by simp
  have small : (1-a/n)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have plus : 0 ≤ (1-b/n)^n := pow_nonneg (by linarith) _
  have m := mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ M by exact_mod_cast hT)
    (show 0 ≤ (1-(1-a/n)^n)+(1-b/n)^n by linarith)
  change dist ((iid μ n).real G) 1 < ε
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr one)]
  linarith

/-- The complete equivalence for symmetric, absolutely continuous Euclidean
probability laws of full support. In particular this includes every
origin-symmetric law with continuous positive density in the manuscript. -/
theorem quantile_hull_iff {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] [μ.IsNegInvariant] (ac : μ ≪ volume) (q : Direction d → ℝ → ℝ)
    (quant : ∀ u p, 0 < p → p < 1 → μ.real (cut u (q u p)) = 1-p) :
    (∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto
      (fun n => (iid μ n).real (success (quantileBody q n) δ n)) atTop (𝓝 1)) ↔
    (∀ a b : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ u, |q u (a/n) / q u (b/n) - 1| < ε) :=
  ⟨quantile_ratio_necessary μ ac q quant,quantile_ratio_sufficient μ q quant⟩

end DirectionalQuantileHull

noncomputable section
namespace DirectionalQuantileHull
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace Pointwise

private lemma projected_no_atoms {d : ℕ} (μ : Measure (Space d)) (ac : μ ≪ volume)
    (u : Direction d) (t : ℝ) : μ {x : Space d | ⟪u.val,x⟫ = t} = 0 := by
  let L := (innerSL ℝ u.val).toLinearMap
  have hp : L.ker ≠ ⊤ := by
    intro e
    have hh : u.val ∈ L.ker := e ▸ Submodule.mem_top
    have hz : ⟪u.val,u.val⟫ = 0 := hh
    rw [real_inner_self_eq_norm_sq,u.property] at hz
    norm_num at hz
  let y := -(t • u.val)
  have eq : {x : Space d | ⟪u.val,x⟫ = t} = (fun x => x+y) ⁻¹' (L.ker : Set (Space d)) := by
    ext x
    change ⟪u.val,x⟫ = t ↔ ⟪u.val,x+ -(t • u.val)⟫ = 0
    rw [inner_add_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,u.property]
    ring_nf
    constructor <;> intro h <;> linarith
  apply ac
  rw [eq,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume L.ker hp

private lemma exists_quantile {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (ac : μ ≪ volume) (u : Direction d) (p : ℝ) (hp : 0<p) (hp' : p<1) :
    ∃ t, μ.real (cut u t) = 1-p := by
  let L := innerSL ℝ u.val
  let ν := μ.map L
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff L.continuous.aemeasurable).mpr inferInstance
  have null (t : ℝ) : ν {t} = 0 := by
    rw [show ν = μ.map L from rfl,Measure.map_apply L.continuous.measurable (measurableSet_singleton _)]
    exact projected_no_atoms μ ac u t
  have continuous : Continuous (cdf ν) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
    rw [(cdf ν).rightLim_eq]
    have ht := (cdf ν).measure_singleton t
    rw [measure_cdf,null] at ht
    have h := ENNReal.ofReal_eq_zero.mp ht.symm
    exact le_antisymm ((cdf ν).mono.leftLim_le le_rfl) (by linarith)
  obtain ⟨l,hl⟩ := ((tendsto_cdf_atBot ν).eventually_lt tendsto_const_nhds
    (show 0 < 1-p by linarith)).exists
  obtain ⟨r,hr⟩ := (tendsto_const_nhds.eventually_lt (tendsto_cdf_atTop ν)
    (show 1-p < 1 by linarith)).exists
  obtain ⟨t,ht⟩ := intermediate_value_univ l r continuous (show 1-p ∈ Icc (cdf ν l) (cdf ν r) from ⟨hl.le,hr.le⟩)
  refine ⟨t,?_⟩
  rw [cdf_eq_real] at ht
  change ((μ.map L) (Iic t)).toReal = _ at ht
  rw [Measure.map_apply L.continuous.measurable measurableSet_Iic] at ht
  exact ht

/-- An upper p-tail directional quantile. Only inputs between zero and one
enter either asymptotic condition for sufficiently large sample sizes. -/
def upperQuantile {d : ℕ} (μ : Measure (Space d)) (u : Direction d) (p : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, μ.real (cut u t) = 1-p then h.choose else 0

theorem upperQuantile_spec {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (ac : μ ≪ volume) (u : Direction d) (p : ℝ) (hp : 0<p) (hp' : p<1) :
    μ.real (cut u (upperQuantile μ u p)) = 1-p := by
  have h := exists_quantile μ ac u p hp hp'
  simpa only [upperQuantile,dite_eq_left h] using h.choose_spec

/-- The manuscript's equivalence for the actual directional quantiles of any
centrally symmetric probability law with continuous positive Lebesgue density. -/
theorem positive_density_criterion {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (f : Space d → ℝ) (continuous : Continuous f) (pos : ∀ x, 0 < f x)
    (density : μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    (∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto
      (fun n => (iid μ n).real (success (quantileBody (upperQuantile μ) n) δ n)) atTop (𝓝 1)) ↔
    (∀ a b : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ u, |upperQuantile μ u (a/n) / upperQuantile μ u (b/n) - 1| < ε) := by
  have ac : μ ≪ volume := density ▸ withDensity_absolutelyContinuous _ _
  have reverse : volume ≪ μ := by
    rw [density]
    exact withDensity_absolutelyContinuous' (ENNReal.continuous_ofReal.comp continuous).aemeasurable
      (.of_forall fun x => (ENNReal.ofReal_pos.mpr (pos x)).ne')
  let _ : μ.IsOpenPosMeasure := reverse.isOpenPosMeasure
  exact quantile_hull_iff μ ac (upperQuantile μ) (upperQuantile_spec μ ac)

end DirectionalQuantileHull
