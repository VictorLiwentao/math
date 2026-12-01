module

public import SolvedProblems.DiversityUnorderedPairs

@[expose] public section
noncomputable section
namespace PairConflictDiversity.Dissimilarity
open Set Finset MeasureTheory
variable {I : Type*} [Fintype I] [DecidableEq I]

def cuts (D : Dissimilarity I) : Finset ℝ :=
  insert 1 <| (Finset.univ.image D.uw).filter fun x => 0<x ∧ x<1
def earlier (D : Dissimilarity I) (s : ℝ) : Finset ℝ := insert 0 (D.cuts.filter (·<s))
def previous (D : Dissimilarity I) (s : ℝ) : ℝ := (D.earlier s).max' ⟨0,mem_insert_self ..⟩
def midpoint (D : Dissimilarity I) (s : ℝ) := (D.previous s+s)/2
def cell (D : Dissimilarity I) (s : ℝ) := Set.Ioc (D.previous s) s

theorem card_cuts (D : Dissimilarity I) : D.cuts.card≤(Fintype.card I).choose 2 + 1 := by
  classical
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  exact (card_filter_le ..).trans (card_image_le.trans (by rw [card_univ]; exact (Sym2.card_subtype_not_diag (α:=I)).le))

theorem cuts_range (D : Dissimilarity I) {s : ℝ} (hs : s∈D.cuts) : 0<s ∧ s≤1 := by
  rcases mem_insert.mp hs with rfl|h
  · norm_num
  · have h' := (mem_filter.mp h).2; exact ⟨h'.1,h'.2.le⟩
theorem previous_nonneg (D : Dissimilarity I) (s : ℝ) : 0≤D.previous s :=
  le_max' _ _ (mem_insert_self ..)
theorem previous_lt (D : Dissimilarity I) {s : ℝ} (hs : s∈D.cuts) : D.previous s<s := by
  have p : D.previous s∈D.earlier s := max'_mem ..
  rcases mem_insert.mp p with h|h
  · rw [h]; exact (D.cuts_range hs).1
  · exact (mem_filter.mp h).2
theorem gap (D : Dissimilarity I) {s a : ℝ} (ha : a∈D.cuts) (lt : a<s) : a≤D.previous s :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,lt⟩))

theorem bottleneck_entry (D : Dissimilarity I) (e f : I×I) :
    ∃ i j, D.bottleneck e f=D.dist i j := by
  unfold bottleneck; simp only [min_def,max_def]; split_ifs <;> exact ⟨_,_,rfl⟩

theorem cuts_of_bottleneck (D : Dissimilarity I) {e f : I×I} (lo : 0<D.bottleneck e f) (hi : D.bottleneck e f<1) :
    D.bottleneck e f∈D.cuts := by
  classical
  obtain ⟨i,j,h⟩ := D.bottleneck_entry e f
  have ne : i≠j := by intro eq; rw [h,eq,D.diag] at lo; exact lt_irrefl _ lo
  let p : Ordered I := ⟨(i,j),ne⟩
  have val : D.uw (forgetOrder p)=D.dist i j := by
    rcases same_order (forget_orient (forgetOrder p)) with eq|eq
    · exact congrArg D.weight eq
    · exact (congrArg D.weight eq).trans (D.symm ..)
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,val.trans h.symm⟩,lo,hi⟩)

theorem cell_unique (D : Dissimilarity I) {s b t : ℝ} (hs : s∈D.cuts) (hb : b∈D.cuts)
    (x : t∈D.cell s) (y : t∈D.cell b) : s=b := by
  rcases lt_trichotomy s b with a|a|a
  · exact False.elim ((not_lt.mpr (x.2.trans (D.gap hs a))) y.1)
  · exact a
  · exact False.elim ((not_lt.mpr (y.2.trans (D.gap hb a))) x.1)

theorem cell_cover (D : Dissimilarity I) {t : ℝ} (ht : t∈Set.Ioc 0 1) :
    ∃ s∈D.cuts,t∈D.cell s := by
  classical
  let T := D.cuts.filter (t≤·)
  have one : 1∈T := mem_filter.mpr ⟨mem_insert_self ..,ht.2⟩
  let s := T.min' ⟨1,one⟩
  have mem : s∈T := min'_mem ..
  have sm := mem_filter.mp mem
  refine ⟨s,sm.1,?_,sm.2⟩
  have p : D.previous s∈D.earlier s := max'_mem ..
  rcases mem_insert.mp p with h|h
  · rw [h]; exact ht.1
  · have h' := mem_filter.mp h
    by_contra! n
    have hmin : s≤D.previous s := min'_le _ _ (mem_filter.mpr ⟨h'.1,n⟩ : D.previous s∈T)
    exact (not_lt.mpr hmin) h'.2

theorem cell_const (D : Dissimilarity I) {s t : ℝ} (hs : s∈D.cuts) (ht : t∈D.cell s) :
    D.integrand t = D.integrand (D.midpoint s) := by
  have m : D.midpoint s∈D.cell s := by
    have h := D.previous_lt hs
    exact ⟨by dsimp [midpoint]; linarith,by dsimp [midpoint]; linarith⟩
  suffices R : D.conflict t=D.conflict (D.midpoint s) from congrArg (fun R => theta R D.weight) R
  funext e f
  apply propext; apply and_congr_right; intro _
  by_cases h : D.bottleneck e f<s
  · have v : D.bottleneck e f≤D.previous s := by
      by_cases pos : 0<D.bottleneck e f
      · exact D.gap (D.cuts_of_bottleneck pos (h.trans_le (D.cuts_range hs).2)) h
      · exact (le_of_not_gt pos).trans (D.previous_nonneg _)
    exact iff_of_true (v.trans_lt ht.1) (v.trans_lt m.1)
  · exact iff_of_false (fun e => h (e.trans_le ht.2)) (fun e => h (e.trans_le m.2))

theorem quadrature (D : Dissimilarity I) :
    D.diversity = ∑ s∈D.cuts,(s-D.previous s)*D.integrand (D.midpoint s) := by
  classical
  let F (s : ℝ) := (D.cell s).indicator (fun _ => D.integrand (D.midpoint s))
  have eq : D.integrand =ᵐ[scaleLaw] fun t => ∑ s∈D.cuts,F s t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    obtain ⟨s,hs,m⟩ := D.cell_cover ht
    rw [sum_eq_single s (fun b hb ne => indicator_of_notMem (fun h => ne (D.cell_unique hb hs h m)) _)
      (by simp [hs])]
    exact (D.cell_const hs m).trans (indicator_of_mem m (fun _ => D.integrand (D.midpoint s))).symm
  unfold diversity
  have hi (s : ℝ) (_ : s∈D.cuts) : Integrable (F s) scaleLaw :=
    (integrable_const _).indicator measurableSet_Ioc
  rw [integral_congr_ae eq,integral_finsetSum D.cuts hi]
  apply sum_congr rfl
  intro s hs
  have sub : D.cell s ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc (D.previous_nonneg _) (D.cuts_range hs).2
  rw [show (∫ t,F s t ∂scaleLaw)=scaleLaw.real (D.cell s)*D.integrand (D.midpoint s) by
    simpa only [F,cell,smul_eq_mul] using integral_indicator_const (μ:=scaleLaw) (D.integrand (D.midpoint s)) (measurableSet_Ioc (a:=D.previous s) (b:=s))]
  congr 1
  have meas : MeasurableSet (D.cell s) := measurableSet_Ioc
  rw [measureReal_def,scaleLaw,Measure.restrict_apply meas,Set.inter_eq_left.mpr sub]
  change (volume (Set.Ioc (D.previous s) s)).toReal=s-D.previous s
  rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (D.previous_lt hs).le)]

end PairConflictDiversity.Dissimilarity
