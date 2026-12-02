module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Order.Filter.Curry
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section

section
namespace EmpiricalHullDepth
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shift (K : Set E) (c : E) := (fun x => c+x) '' K

def Near (K L : Set E) (r : ℝ) := ∀ x ∈ K, ∃ y ∈ L, dist x y ≤ r

theorem shift_compact {K : Set E} (h : IsCompact K) (c : E) : IsCompact (shift K c) :=
  h.image (continuous_const.add continuous_id)

theorem shift_convex {K : Set E} (h : Convex ℝ K) (c : E) : Convex ℝ (shift K c) :=
  h.vadd c

theorem near_of_hausdorff {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (kn : K.Nonempty) (ln : L.Nonempty) {r : ℝ} (h : hausdorffDist K L ≤ r) : Near K L r := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := hL.exists_infDist_eq_dist ln x
  exact ⟨y,hy,eq ▸ (infDist_le_hausdorffDist_of_mem hx
    (hausdorffEDist_ne_top_of_nonempty_of_bounded kn ln hK.isBounded hL.isBounded)).trans h⟩

theorem translated_near {K L : Set E} {r : ℝ} (n : Near K L r) (a b : E) :
    Near (shift K a) (shift L b) (r + dist a b) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,le⟩ := n x hx
  refine ⟨b+y,⟨y,hy,rfl⟩,?_⟩
  calc
    dist (a+x) (b+y) ≤ dist (a+x) (a+y) + dist (a+y) (b+y) := dist_triangle ..
    _ ≤ _ := by simpa only [dist_add_left,dist_add_right] using add_le_add le (le_refl (dist a b))

theorem separating_unit {K : Set E} (hc : IsCompact K) (kn : K.Nonempty) (cv : Convex ℝ K)
    {y : E} (out : y ∉ K) : ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ K, ⟪u,x⟫_ℝ < ⟪u,y⟫_ℝ := by
  obtain ⟨z,hz,eq⟩ := exists_norm_eq_iInf_of_complete_convex kn hc.isComplete cv y
  have p : 0 < ‖y-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => out (e ▸ hz))
  refine ⟨‖y-z‖⁻¹ • (y-z),by simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),p.ne'],?_⟩
  intro x hx
  have v := (norm_eq_iInf_iff_real_inner_le_zero cv hz).mp eq x hx
  have w := real_inner_self_eq_norm_sq (y-z)
  simp only [inner_sub_right] at v w
  simp only [real_inner_smul_left]
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr p)
  nlinarith [sq_pos_of_pos p]

theorem inner_diff_le {u : E} (hu : ‖u‖ = 1) (x y : E) :
    ⟪u,x⟫_ℝ - ⟪u,y⟫_ℝ ≤ dist x y := by
  simpa only [inner_sub_right,hu,one_mul,dist_eq_norm] using real_inner_le_norm u (x-y)

/-- If one translate excludes the query, a translate of the other body at Hausdorff
distance at most twice the original distance excludes the same query. -/
theorem align {K L : Set E} (hc : IsCompact L) (ln : L.Nonempty) (cv : Convex ℝ L)
    {r : ℝ} (hr : 0 ≤ r) (kl : Near K L r) (lk : Near L K r) {c y : E} (hy : y ∉ shift L c) :
    ∃ b, y ∉ shift K b ∧ Near (shift L c) (shift K b) (2*r) ∧ Near (shift K b) (shift L c) (2*r) := by
  obtain ⟨u,hu,sep⟩ := separating_unit (shift_compact hc c) (ln.image _) (shift_convex cv c) hy
  let b := c - r • u
  have len : dist c b = r := by
    simp [b,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu]
  refine ⟨b,?_,by simpa [len,two_mul] using translated_near lk c b,
    by simpa [dist_comm b c,len,two_mul] using translated_near kl b c⟩
  rintro ⟨k,hk,e⟩
  obtain ⟨l,hl,le⟩ := kl k hk
  have hsep := sep (c+l) ⟨l,hl,rfl⟩
  have hnear := (inner_diff_le hu k l).trans le
  rw [←e] at hsep
  simp only [b,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hu,one_pow,mul_one] at hsep
  linarith


variable [FiniteDimensional ℝ E] [Nontrivial E]

def band (K : Set E) (b : ℝ) := {x | infDist x (frontier K) ≤ b}

theorem outer_cover {K L : Set E} {r s b : ℝ} (kn : K.Nonempty) (n : Near L K r)
    (bound : r+s ≤ b) : thickening s L ⊆ K ∪ band K b := by
  intro x hx
  by_cases h : x ∈ K
  · exact Or.inl h
  obtain ⟨l,hl,ds⟩ := mem_thickening_iff.mp hx
  obtain ⟨k,hk,dr⟩ := n l hl
  have ne : Kᶜ ≠ univ := by simpa using kn.ne_empty
  obtain ⟨w,hw,eq⟩ := exists_mem_frontier_infDist_compl_eq_dist (show x ∈ Kᶜ from h) ne
  rw [compl_compl] at eq
  rw [frontier_compl] at hw
  apply Or.inr
  calc
    infDist x (frontier K) ≤ dist x w := infDist_le_dist_of_mem hw
    _ = infDist x K := eq.symm
    _ ≤ dist x k := infDist_le_dist_of_mem hk
    _ ≤ dist x l + dist l k := dist_triangle ..
    _ ≤ b := by linarith

theorem inner_cover {K L : Set E} {r s b : ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (ln : L.Nonempty) (cv : Convex ℝ L) (n : Near K L r) (b0 : 0 ≤ b) (bound : r+s ≤ b) :
    thickening s (K \ band K b) ⊆ L := by
  intro w hw
  obtain ⟨x,⟨hx,deep⟩,ds⟩ := mem_thickening_iff.mp hw
  have depth : b < infDist x (frontier K) := lt_of_not_ge deep
  obtain ⟨v,hv,eq⟩ := hK.exists_mem_frontier_infDist_compl_eq_dist hx
  have dd : b < infDist x Kᶜ := by rw [eq]; exact depth.trans_le (infDist_le_dist_of_mem hv)
  by_contra out
  obtain ⟨u,hu,sep⟩ := separating_unit hL ln cv out
  let z := x + b • u
  have disk : dist x z = b := by simp [z,dist_eq_norm,norm_smul,hu,Real.norm_eq_abs,abs_of_nonneg b0]
  have inside : z ∈ K := by
    by_contra outside
    have H := infDist_le_dist_of_mem (x:=x) (show z ∈ Kᶜ from outside)
    linarith
  obtain ⟨l,hl,dr⟩ := n z inside
  have one := (inner_diff_le hu z l).trans dr
  have two := (inner_diff_le hu w x).trans_lt ds
  have three := sep l hl
  simp only [z,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at one
  linarith

variable [MeasurableSpace E] [BorelSpace E]

def excludedMass (P : Measure E) (K : Set E) (y : E) :=
  sSup {m | ∃ c : E, y ∉ shift K c ∧ m = P.real (shift K c)}

def translativeDepth (P : Measure E) (K : Set E) (y : E) := 1 - excludedMass P K y
def boundaryMass (P : Measure E) (K : Set E) (b : ℝ) := ⨆ c : E, P.real (band (shift K c) b)

theorem measure_at_most_one (P : Measure E) [IsProbabilityMeasure P] (S : Set E) :
    P.real S ≤ 1 := by simpa using (measureReal_mono (μ:=P) (subset_univ S))

theorem excluded_nonneg (P : Measure E) (K : Set E) (y : E) : 0 ≤ excludedMass P K y :=
  Real.sSup_nonneg (by rintro _ ⟨_,_,rfl⟩; exact measureReal_nonneg)

theorem excluded_bound (P : Measure E) [IsProbabilityMeasure P] (K : Set E) {c y : E}
    (hc : y ∉ shift K c) : P.real (shift K c) ≤ excludedMass P K y :=
  le_csSup ⟨1,by rintro _ ⟨c,_,rfl⟩; apply measure_at_most_one⟩ ⟨c,hc,rfl⟩

theorem band_bound (P : Measure E) [IsProbabilityMeasure P] (K : Set E) (c : E) (b : ℝ) :
    P.real (band (shift K c) b) ≤ boundaryMass P K b :=
  le_ciSup (f := fun c => P.real (band (shift K c) b)) ⟨1,by rintro _ ⟨u,rfl⟩; exact measure_at_most_one P _⟩ c

theorem prokhorov (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : ℝ} (hs : levyProkhorovDist P Q < s) {B : Set E} (hm : MeasurableSet B) :
    P.real B ≤ Q.real (thickening s B) + s := by
  have sp : 0 < s := ENNReal.toReal_nonneg.trans_lt hs
  have e : levyProkhorovEDist P Q < ENNReal.ofReal s :=
    (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top P Q)).mpr hs
  have bound := left_measure_le_of_levyProkhorovEDist_lt e hm
  have fin : Q (thickening (ENNReal.ofReal s).toReal B) + ENNReal.ofReal s ≠ ⊤ := by finiteness
  simpa only [measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal sp.le] using ENNReal.toReal_mono fin bound


/-- Uniform perturbation of translative depth in both the probability law and the
compact convex testing body. The boundary mass always refers to P and translates of K. -/
theorem uniform_stability (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {K L : Set E} (hk : IsCompact K) (hl : IsCompact L) (kn : K.Nonempty) (ln : L.Nonempty)
    (kc : Convex ℝ K) (lc : Convex ℝ L) {r s ε : ℝ} (hr : hausdorffDist K L ≤ r)
    (hs : levyProkhorovDist P Q < s) (eps : 0 < ε) :
    (⨆ y : E, |translativeDepth Q L y - translativeDepth P K y|) ≤
      s + boundaryMass P K (2*r+s+ε) := by
  let B := 2*r+s+ε
  have r0 := hausdorffDist_nonneg.trans hr
  have s0 : 0 < s := ENNReal.toReal_nonneg.trans_lt hs
  have b0 : 0 ≤ B := by dsimp [B]; linarith
  have width : 2*r + s ≤ B := by dsimp [B]; linarith
  have hb : 0 ≤ boundaryMass P K B := Real.iSup_nonneg (fun _ => measureReal_nonneg)
  have nn := add_nonneg s0.le hb
  have kl := near_of_hausdorff hk hl kn ln hr
  have lk : Near L K r := near_of_hausdorff hl hk ln kn (by rwa [hausdorffDist_comm])
  apply Real.iSup_le _ nn
  intro y
  have up : excludedMass Q L y ≤ excludedMass P K y + (s + boundaryMass P K B) := by
    apply Real.sSup_le _ (add_nonneg (excluded_nonneg ..) nn)
    rintro _ ⟨c,hy,rfl⟩
    obtain ⟨b,out,n,_⟩ := align hl ln lc r0 kl lk hy
    have p := prokhorov Q P (by rwa [levyProkhorovDist_comm]) (shift_compact hl c).isClosed.measurableSet
    have co := outer_cover ((kn.image _) : (shift K b).Nonempty) n width
    have m := (measureReal_mono (μ:=P) co).trans (measureReal_union_le _ _)
    change P.real (thickening s (shift L c)) ≤ P.real (shift K b) + P.real (band (shift K b) B) at m
    linarith [excluded_bound P K out,band_bound P K b B]
  have down : excludedMass P K y ≤ excludedMass Q L y + (s + boundaryMass P K B) := by
    apply Real.sSup_le _ (add_nonneg (excluded_nonneg ..) nn)
    rintro _ ⟨c,hy,rfl⟩
    obtain ⟨b,out,n,_⟩ := align hk kn kc r0 lk kl hy
    let U := shift K c
    let V := shift L b
    let F := band U B
    have Fm : MeasurableSet F := (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
    have deep := prokhorov P Q hs ((shift_compact hk c).isClosed.measurableSet.diff Fm)
    have co : thickening s (U \ F) ⊆ V := inner_cover (shift_compact hk c) (shift_compact hl b)
      (ln.image _) (shift_convex lc b) n b0 width
    have pieces : P.real U ≤ P.real (U \ F) + P.real F := by
      apply (measureReal_mono (μ:=P) (s₂ := (U \ F) ∪ F) ?_).trans (measureReal_union_le _ _)
      intro x hx
      by_cases h : x ∈ F
      · exact Or.inr h
      · exact Or.inl ⟨hx,h⟩
    change P.real (U \ F) ≤ Q.real (thickening s (U \ F)) + s at deep
    have md := measureReal_mono (μ:=Q) co
    have ex : Q.real V ≤ excludedMass Q L y := excluded_bound Q L out
    have bd : P.real F ≤ boundaryMass P K B := band_bound P K c B
    change P.real U ≤ _
    linarith
  change |(1-excludedMass Q L y)-(1-excludedMass P K y)| ≤ s + boundaryMass P K B
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end EmpiricalHullDepth
end

section
namespace EmpiricalHullDepth
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem frontier_shift (K : Set E) (c : E) : frontier (shift K c) = shift (frontier K) c :=
  ((Homeomorph.addLeft c).image_frontier K).symm

theorem compact_front {K : Set E} (hk : IsCompact K) : IsCompact (frontier K) :=
  hk.of_isClosed_subset isClosed_frontier (hk.isClosed.frontier_subset)

theorem nonempty_front {K : Set E} (hk : IsCompact K) (kn : K.Nonempty) :
    (frontier K).Nonempty := by
  obtain ⟨x,hx⟩ := kn
  obtain ⟨y,hy,_⟩ := hk.exists_mem_frontier_infDist_compl_eq_dist hx
  exact ⟨y,hy⟩

theorem band_move {K : Set E} (hk : IsCompact K) (kn : K.Nonempty) (c d : E) {b δ : ℝ}
    (sb : b + dist c d < δ) : band (shift K c) b ⊆ thickening δ (frontier (shift K d)) := by
  intro x hx
  obtain ⟨w,hw,hd⟩ := (compact_front (shift_compact hk c)).exists_infDist_eq_dist
    (nonempty_front (shift_compact hk c) (kn.image _)) x
  change infDist x (frontier (shift K c)) ≤ b at hx
  rw [hd] at hx
  rw [frontier_shift] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  apply mem_thickening_iff.mpr
  refine ⟨d+v,frontier_shift K d ▸ (show d+v ∈ shift (frontier K) d from ⟨v,hv,rfl⟩),?_⟩
  calc
    dist x (d+v) ≤ dist x (c+v) + dist (c+v) (d+v) := dist_triangle ..
    _ < δ := by simpa only [dist_add_right] using lt_of_le_of_lt (add_le_add_left hx (dist c d)) sb

theorem far_band {K A : Set E} (hk : IsCompact K) (kn : K.Nonempty) {U V : ℝ}
    (ba : ∀ x ∈ A, ‖x‖ ≤ U) (bk : ∀ k ∈ K, ‖k‖ ≤ V) {c : E} {b : ℝ} (hb : b ≤ 1)
    (far : U + 1 + V < ‖c‖) : Disjoint A (band (shift K c) b) := by
  apply Set.disjoint_left.mpr
  intro x hx hband
  obtain ⟨w,hw,hd⟩ := (compact_front (shift_compact hk c)).exists_infDist_eq_dist
    (nonempty_front (shift_compact hk c) (kn.image _)) x
  change infDist x (frontier (shift K c)) ≤ b at hband
  rw [hd,dist_eq_norm] at hband
  rw [frontier_shift] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  have h1 := ba x hx
  have h2 := bk v (hk.isClosed.frontier_subset hv)
  have decomp : x - (x - (c+v)) - v = c := by abel
  have h3 : ‖c‖ ≤ ‖x‖ + ‖x-(c+v)‖ + ‖v‖ := by
    calc
      _ = ‖x - (x - (c+v)) - v‖ := congrArg norm decomp.symm
      _ ≤ ‖x - (x - (c+v))‖ + ‖v‖ := norm_sub_le .. 
      _ ≤ _ := add_le_add (norm_sub_le ..) le_rfl
  linarith

theorem band_small (P : Measure E) [IsProbabilityMeasure P] {K A : Set E}
    (hk : IsCompact K) (kn : K.Nonempty) (ha : IsCompact A) (full : ∀ᵐ x ∂P, x ∈ A)
    (null : ∀ c, P (frontier (shift K c)) = 0) {ε : ℝ} (eps : 0 < ε) :
    ∃ δ > 0, ∀ b ≤ δ, boundaryMass P K b ≤ ε := by
  classical
  have localBound (c : E) : ∃ a > (0:ℝ), P.real (thickening (3*a) (frontier (shift K c))) < ε := by
    let S := frontier (shift K c)
    have h := tendsto_measure_thickening_of_isClosed (μ:=P) (s:=S)
      (show ∃ R > (0:ℝ), P (thickening R S) ≠ ⊤ from ⟨1,zero_lt_one,measure_ne_top _ _⟩) isClosed_frontier
    rw [show P S = 0 from null c] at h
    have l : Tendsto (fun r => P.real (thickening r S)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    obtain ⟨r,hr,small⟩ := ((l.eventually_lt_const eps).and self_mem_nhdsWithin).exists
    exact ⟨r/3,by have hpos : 0<r := small; linarith,by simpa only [show 3*(r/3)=r by ring] using hr⟩
  choose a pos small using localBound
  obtain ⟨U,hu⟩ := ha.isBounded.exists_norm_le
  obtain ⟨V,hv⟩ := hk.isBounded.exists_norm_le
  let R := U+1+V
  let D := closedBall (0:E) R
  obtain ⟨I,cover⟩ := (isCompact_closedBall (0:E) R).elim_finite_subcover
    (fun c : E => ball c (a c)) (fun _ => isOpen_ball) (by intro c _; exact mem_iUnion.mpr ⟨c,mem_ball_self (pos c)⟩)
  obtain ⟨δ,dp,dle⟩ : ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ c ∈ I, δ ≤ a c := by
    clear cover
    induction I using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
    | insert i s hi ih =>
      obtain ⟨l,lp,lb,hh⟩ := ih
      exact ⟨min l (a i),lt_min lp (pos i),(min_le_left ..).trans lb,fun c hc =>
        (Finset.mem_insert.mp hc).elim (fun e => e ▸ min_le_right ..) (fun h => (min_le_left ..).trans (hh c h))⟩
  refine ⟨δ,dp,fun b ub => Real.iSup_le (fun c => ?_) eps.le⟩
  by_cases h : c ∈ D
  · obtain ⟨d,hi⟩ := mem_iUnion.mp (cover h)
    obtain ⟨hd,hball⟩ := mem_iUnion.mp hi
    have ds : dist c d < a d := hball
    apply (measureReal_mono (μ:=P) (band_move hk kn c d (δ := 3*a d) (b:=b) (by linarith [dle.2 d hd,pos d]))).trans
    exact (small d).le
  · have far : R < ‖c‖ := by simpa [D,mem_closedBall,dist_zero_right] using h
    have zero : P (band (shift K c) b) = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (full.mono fun x hx => Set.disjoint_left.mp
        (far_band hk kn hu hv (ub.trans dle.1) far) hx)
    simp [measureReal_def,zero,eps.le]

end EmpiricalHullDepth
end

section
namespace EmpiricalHullDepth
open Set Metric Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction
variable {E Ω : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
  [MeasurableSpace Ω]

/-- Empirical law of the first n+1 observations. -/
def empirical (z : ℕ → E) (n : ℕ) : Measure E :=
  ((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), Measure.dirac (z i)

instance empirical_probability (z : ℕ → E) (n : ℕ) : IsProbabilityMeasure (empirical z n) := by
  constructor
  simp [empirical,Measure.smul_apply,Measure.finsetSum_apply,ENNReal.inv_mul_cancel]

theorem empirical_integral (z : ℕ → E) (n : ℕ) (f : E →ᵇ ℝ) :
    ∫ x, f x ∂empirical z n = ((n+1:ℕ):ℝ)⁻¹ * ∑ i ∈ Finset.range (n+1), f (z i) := by
  rw [empirical,integral_smul_measure,integral_finsetSum_measure (fun i _ => f.integrable _)]
  simp [ENNReal.toReal_add]

theorem empirical_weak (M : Measure Ω) [IsProbabilityMeasure M] (X : ℕ → Ω → E)
    (mx : ∀ n, Measurable (X n)) (ind : Pairwise (fun i j => IndepFun (X i) (X j) M))
    (idist : ∀ n, IdentDistrib (X n) (X 0) M M) :
    ∀ᵐ ω ∂M, Tendsto (fun n => levyProkhorovDist (empirical (fun i => X i ω) n) (M.map (X 0))) atTop (𝓝 0) := by
  let P : ProbabilityMeasure E := ⟨M.map (X 0),(Measure.isProbabilityMeasure_map_iff (mx 0).aemeasurable).mpr inferInstance⟩
  let Pn (u : Ω × ℕ) : ProbabilityMeasure E := ⟨empirical (fun i => X i u.1) u.2,inferInstance⟩
  have weak : Tendsto Pn ((ae M).curry atTop) (𝓝 P) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    let Y i := f ∘ X i
    have hY (n : ℕ) : Measurable (Y n) := f.continuous.measurable.comp (mx n)
    have int : Integrable (Y 0) M := (f.integrable (M.map (X 0))).comp_measurable (mx 0)
    have indY : Pairwise (fun i j => IndepFun (Y i) (Y j) M) :=
      fun _ _ h => (ind h).comp f.continuous.measurable f.continuous.measurable
    have sl := strong_law_ae Y int indY (fun i => (idist i).comp f.continuous.measurable)
    apply Filter.Tendsto.curry (f := fun ω n => ∫ x, f x ∂(Pn (ω,n) : Measure E))
    filter_upwards [sl] with ω hω
    have h' := hω.comp (tendsto_add_atTop_nat 1)
    have targ : ∫ x, f x ∂(P : Measure E) = ∫ w, Y 0 w ∂M := by
      exact integral_map (mx 0).aemeasurable f.continuous.aestronglyMeasurable
    simp only [targ]
    simpa only [Pn,ProbabilityMeasure.coe_mk,empirical_integral,Function.comp_def,Y,smul_eq_mul,Nat.cast_add,Nat.cast_one] using h'
  have metr := LevyProkhorov.probabilityMeasureHomeomorph.continuous.continuousAt.tendsto.comp weak
  have real_lim : Tendsto (fun u : Ω × ℕ => levyProkhorovDist (empirical (fun i => X i u.1) u.2)
      (M.map (X 0))) ((ae M).curry atTop) (𝓝 0) := by
    have J := metr.dist (tendsto_const_nhds (x := LevyProkhorov.probabilityMeasureHomeomorph P))
    simp only [dist_self,Function.comp_apply,LevyProkhorov.dist_probabilityMeasure_def] at J
    exact J
  have ea (j : ℕ) : ∀ᵐ ω ∂M, ∀ᶠ n in atTop, levyProkhorovDist (empirical (fun i => X i ω) n)
      (M.map (X 0)) ∈ ball (0:ℝ) (1 / (j+1:ℝ)) := real_lim.eventually (ball_mem_nhds _ (by positivity))
  filter_upwards [ae_all_iff.mpr ea] with ω hω
  exact nhds_basis_ball_inv_nat_succ.tendsto_right_iff.mpr fun j _ => hω j

end EmpiricalHullDepth
end

section
namespace EmpiricalHullDepth
open Set Metric MeasureTheory Filter
open scoped Pointwise Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def points (z : ℕ → E) (n : ℕ) : Set E := z '' ↑(Finset.range (n+1))
def sampleHull (z : ℕ → E) (n : ℕ) := convexHull ℝ (points z n)

theorem points_ne (z : ℕ → E) (n : ℕ) : (points z n).Nonempty :=
  ⟨z 0,0,by simp,rfl⟩

theorem sample_mem (z : ℕ → E) {i n : ℕ} (hi : i ≤ n) : z i ∈ sampleHull z n :=
  subset_convexHull ℝ _ ⟨i,Finset.mem_range.mpr (by omega),rfl⟩

theorem sample_compact (z : ℕ → E) (n : ℕ) : IsCompact (sampleHull z n) :=
  (((Finset.range (n+1)).finite_toSet.image z).isCompact_convexHull ℝ)

theorem hull_limit {S : Set E} (hs : IsCompact S) (z : ℕ → E) (zin : ∀ n, z n ∈ S)
    (dense : ∀ x ∈ S, ∀ ε > (0:ℝ), ∃ i, dist x (z i) < ε) :
    Tendsto (fun n => hausdorffDist (sampleHull z n) (closure (convexHull ℝ S))) atTop (𝓝 0) := by
  classical
  let K := closure (convexHull ℝ S)
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  let a := ε/3
  have ap : 0<a := by dsimp [a]; positivity
  have cover : S ⊆ ⋃ i : ℕ, ball (z i) a := by
    intro x hx
    obtain ⟨i,hi⟩ := dense x hx a ap
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨I,sub⟩ := hs.elim_finite_subcover _ (fun _ => isOpen_ball) cover
  filter_upwards [eventually_ge_atTop (I.sup id)] with n hn
  let H := sampleHull z n
  have small : S ⊆ H + closedBall (0:E) a := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
    obtain ⟨memI,close⟩ := mem_iUnion.mp hi
    have hdist : dist x (z i) < a := close
    exact ⟨z i,sample_mem z ((Finset.le_sup (f:=id) memI).trans hn),x-z i,
      by simpa [dist_zero_right,← dist_eq_norm] using hdist.le,by abel⟩
  have closed : IsClosed (H + closedBall (0:E) a) :=
    ((sample_compact z n).add (isCompact_closedBall _ _)).isClosed
  have cv : Convex ℝ (H + closedBall (0:E) a) := (convex_convexHull ℝ _).add (convex_closedBall _ _)
  have big : K ⊆ H + closedBall (0:E) a := closure_minimal (convexHull_min small cv) closed
  have inc : H ⊆ K := (convexHull_mono (by rintro _ ⟨i,_,rfl⟩; exact zin i)).trans subset_closure
  have d : hausdorffDist H K ≤ a := by
    apply hausdorffDist_le_of_mem_dist ap.le
    · intro x hx; exact ⟨x,inc hx,by simpa using ap.le⟩
    · intro y hy
      obtain ⟨x,hx,v,hv,rfl⟩ := big hy
      refine ⟨x,hx,?_⟩
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  exact d.trans_lt (by dsimp [a]; linarith)

end EmpiricalHullDepth
end

section
namespace EmpiricalHullDepth
open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

theorem path_dense (P : Measure E) [IsProbabilityMeasure P] (z : ℕ → E)
    (h : Tendsto (fun n => levyProkhorovDist (empirical z n) P) atTop (𝓝 0)) :
    ∀ x ∈ P.support, ∀ ε > (0:ℝ), ∃ i, dist x (z i) < ε := by
  intro x hx ε ep
  let C := ball x (ε/2)
  have hp : 0 < P C := (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds _ (by linarith))
  have pr : 0 < P.real C := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  let s := min (ε/2) (P.real C/2)
  have sp : 0 < s := lt_min (by linarith) (by linarith)
  obtain ⟨n,hn⟩ := (h.eventually_lt_const sp).exists
  have inc := prokhorov P (empirical z n) (show levyProkhorovDist P (empirical z n) < s by
    rwa [levyProkhorovDist_comm]) (show MeasurableSet C from isOpen_ball.measurableSet)
  by_contra! none
  have outside (i : ℕ) : z i ∉ thickening s C := by
    rintro hi
    obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp hi
    have dxy : dist x y < ε/2 := by simpa only [dist_comm x y] using (show dist y x < ε/2 from hy)
    have k := dist_triangle x y (z i)
    rw [dist_comm y (z i)] at k
    linarith [none i,min_le_left (ε/2) (P.real C/2)]
  have zero : empirical z n (thickening s C) = 0 := by
    simp [empirical,Measure.smul_apply,Measure.finsetSum_apply,Measure.dirac_apply' _ isOpen_thickening.measurableSet,
      outside]
  rw [measureReal_def (μ:=empirical z n),zero,ENNReal.toReal_zero,zero_add] at inc
  linarith [show s ≤ P.real C/2 from min_le_right ..]

theorem depth_limit (P : Measure E) [IsProbabilityMeasure P] {S K : Set E}
    (hs : IsCompact S) (full : ∀ᵐ x ∂P, x ∈ S) (hk : IsCompact K) (kn : K.Nonempty) (kc : Convex ℝ K)
    (null : ∀ c, P (frontier (shift K c)) = 0) (Q : ℕ → Measure E) [∀ n,IsProbabilityMeasure (Q n)]
    (L : ℕ → Set E) (lc : ∀ n, IsCompact (L n)) (ln : ∀ n, (L n).Nonempty) (lv : ∀ n, Convex ℝ (L n))
    (hd : Tendsto (fun n => hausdorffDist (L n) K) atTop (𝓝 0))
    (hp : Tendsto (fun n => levyProkhorovDist (Q n) P) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ y, |translativeDepth (Q n) (L n) y - translativeDepth P K y|) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ,dp,bound⟩ := band_small P hk kn hs full null (show 0 < ε/2 by linarith)
  let a := min (δ/4) (ε/4)
  have ap : 0 < a := lt_min (by linarith) (by linarith)
  filter_upwards [hd.eventually_lt_const ap,hp.eventually_lt_const ap] with n dh ph
  have ds : hausdorffDist K (L n) ≤ a := by rw [hausdorffDist_comm]; exact dh.le
  have ps : levyProkhorovDist P (Q n) < a := by rw [levyProkhorovDist_comm P]; exact ph
  have z := uniform_stability P (Q n) hk (lc n) kn (ln n) kc (lv n) ds ps ap
  have mass := bound (2*a+a+a) (by linarith [show a ≤ δ/4 from min_le_left ..])
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
  linarith [show a ≤ ε/4 from min_le_right ..]

/-- The same observations determine both the empirical testing hull and the empirical probability
law. For compact support and null translates of its convex hull boundary the entire depth function
converges uniformly almost surely. Pairwise independence and identical laws suffice. -/
theorem iid_compact_hull (M : Measure Ω) [IsProbabilityMeasure M] (X : ℕ → Ω → E)
    (mx : ∀ n, Measurable (X n)) (ind : Pairwise (fun i j => IndepFun (X i) (X j) M))
    (idist : ∀ n, IdentDistrib (X n) (X 0) M M)
    (Scompact : IsCompact (M.map (X 0)).support)
    (null : ∀ c, M.map (X 0) (frontier (shift (closure (convexHull ℝ (M.map (X 0)).support)) c)) = 0) :
    let P := M.map (X 0)
    let K := closure (convexHull ℝ P.support)
    ∀ᵐ ω ∂M, Tendsto (fun n => ⨆ y, |translativeDepth (empirical (fun i => X i ω) n)
      (sampleHull (fun i => X i ω) n) y - translativeDepth P K y|) atTop (𝓝 0) := by
  let P := M.map (X 0)
  let K := closure (convexHull ℝ P.support)
  haveI pp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (mx 0).aemeasurable).mpr inferInstance
  have hc : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_convexHull.mpr Scompact.isBounded).closure
  have kn : K.Nonempty := (P.nonempty_support (by exact NeZero.ne P)).mono
    ((subset_convexHull ℝ _).trans subset_closure)
  have inS (n : ℕ) : ∀ᵐ ω ∂M, X n ω ∈ P.support := by
    apply (ae_map_iff (mx n).aemeasurable P.isClosed_support.measurableSet).mp
    rw [(idist n).map_eq]
    exact P.support_mem_ae
  filter_upwards [ae_all_iff.mpr inS,empirical_weak M X mx ind idist] with ω zin weak
  let z i := X i ω
  apply depth_limit P Scompact P.support_mem_ae hc kn (convex_convexHull ℝ _).closure null
    (empirical z) (sampleHull z) (sample_compact z)
    (fun n => (points_ne z n).mono (subset_convexHull ℝ _)) (fun n => convex_convexHull ℝ _)
    (hull_limit Scompact z zin (path_dense P z weak)) weak

end EmpiricalHullDepth
end
