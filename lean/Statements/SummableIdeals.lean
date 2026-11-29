module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

section

namespace SummableRestrictions

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem finite_bound (μ : Measure ℕ) (s : Finset ℕ) {t : ℝ≥0∞}
    (h : ∀ n ∈ s, μ {n} ≤ t) : μ (s : Set ℕ) ≤ s.card * t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert,Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    calc
      μ (insert a (s : Set ℕ)) ≤ μ {a} + μ (s : Set ℕ) := measure_union_le _ _
      _ ≤ t + s.card * t := add_le_add (h _ (Finset.mem_insert_self ..))
        (ih fun n hn => h n (Finset.mem_insert_of_mem hn))
      _ = _ := add_comm ..

theorem prefix_finite (μ : Measure ℕ) (h : ∀ n, μ {n} ≠ ⊤) (L : ℕ) :
    μ (Set.Iio L) ≠ ⊤ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have he : Set.Iio (L+1) = {L} ∪ Set.Iio L := by ext n; simp <;> omega
    rw [he]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h _,ih⟩) (measure_union_le _ _)

theorem high_tail (μ : Measure ℕ) (hinf : μ univ = ⊤) (atoms : ∀ n, μ {n} ≠ ⊤)
    (L b : ℕ) : ∃ B, L < B ∧ (b : ℝ≥0∞) < μ (Set.Ico L B) := by
  have tail : μ (Set.Ici L) = ⊤ := by
    by_contra hn
    have u : (Set.Iio L ∪ Set.Ici L : Set ℕ) = univ := by ext n; simp <;> omega
    have h := measure_union_le (μ := μ) (Set.Iio L) (Set.Ici L)
    rw [u,hinf] at h
    exact ENNReal.add_ne_top.mpr ⟨prefix_finite μ atoms L,hn⟩ (top_le_iff.mp h)
  have hun : (⋃ B : ℕ, Set.Ico L B) = Set.Ici L := by
    ext n; simp only [mem_iUnion,mem_Ico,mem_Ici]
    exact ⟨fun ⟨_,hl,_⟩ => hl,fun hl => ⟨n+1,hl,Nat.lt_succ_self _⟩⟩
  have mono : Monotone (Set.Ico L) := fun _ _ h _ hn => ⟨hn.1,lt_of_lt_of_le hn.2 h⟩
  rw [← hun,mono.measure_iUnion] at tail
  obtain ⟨B,hB⟩ := lt_iSup_iff.mp (show (b : ℝ≥0∞) < ⨆ B : ℕ, μ (Set.Ico L B) by
    rw [tail]; exact ENNReal.natCast_lt_top _)
  refine ⟨B,?_,hB⟩
  by_contra! le
  rw [Set.Ico_eq_empty_of_le le,measure_empty] at hB
  exact (not_lt_of_ge bot_le) hB

/-- Preservation of finite mass gives a uniform bound on all sets of
sufficiently small mass. No continuity of the reduction is required. -/
theorem uniform_bound (μ ν : Measure ℕ)
    (small : ∀ s, μ s ≠ ⊤ → ν s ≠ ⊤) :
    ∃ j : ℕ, ∀ s, μ s ≤ (1 / 2 : ℝ≥0∞)^j → ν s ≤ j := by
  by_contra! h
  choose s hs ht using h
  have hμ : μ (⋃ j, s j) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hs))
    rw [ENNReal.tsum_geometric]
    exact (ENNReal.inv_lt_top.mpr (by norm_num)).ne
  obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt (small _ hμ)
  exact (hj.trans (ht j)).not_ge (measure_mono (subset_iUnion s j))

theorem singleton_bound (μ ν : Measure ℕ) (atoms : ∀ n, μ {n} ≠ ⊤)
    (tall : Tendsto (fun n : ℕ => μ {n}) atTop (𝓝 0))
    (small : ∀ s, μ s ≠ ⊤ → ν s ≠ ⊤) (j : ℕ)
    (uniform : ∀ s, μ s ≤ (1/2 : ℝ≥0∞)^j → ν s ≤ j) :
    ∃ K : ℕ, ∀ n : ℕ, ν {n} ≤ K := by
  have pos : 0 < (1/2 : ℝ≥0∞)^j := (pow_ne_zero _ (by norm_num : (1/2 : ℝ≥0∞) ≠ 0)).bot_lt
  obtain ⟨L,hL⟩ := eventually_atTop.mp (tall.eventually_lt_const pos)
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (small _ (prefix_finite μ atoms L))
  refine ⟨max k j,fun n => ?_⟩
  by_cases hn : n < L
  · exact (measure_mono (μ := ν) (show ({n} : Set ℕ) ⊆ Iio L from singleton_subset_iff.mpr hn)).trans
      (hk.le.trans (Nat.cast_le.mpr (le_max_left _ _)))
  · exact (uniform _ (hL n (Nat.le_of_not_gt hn)).le).trans (Nat.cast_le.mpr (le_max_right _ _))

/-- The image of a finite sample after discarding a bounded prefix. -/
def tailImage (f : ℕ → ℕ) (n e : ℕ) : Finset ℕ :=
  ((Finset.range n).image f).filter (fun t => e ≤ t)

theorem tailImage_mem (f : ℕ → ℕ) (n e t : ℕ) :
    t ∈ tailImage f n e ↔ (∃ m < n, f m = t) ∧ e ≤ t := by
  simp [tailImage]

theorem tailImage_card (f : ℕ → ℕ) (n e : ℕ) : (tailImage f n e).card ≤ n := by
  calc
    _ ≤ ((Finset.range n).image f).card := Finset.card_filter_le _ _
    _ ≤ (Finset.range n).card := Finset.card_image_le
    _ = n := Finset.card_range _

theorem tailImage_cover (f : ℕ → ℕ) (n e : ℕ) :
    Iio n ⊆ f ⁻¹' (Iio e ∪ (tailImage f n e : Set ℕ)) := by
  intro m hm
  rcases lt_or_ge (f m) e with small | large
  · exact Or.inl small
  · exact Or.inr ((tailImage_mem f n e _).2 ⟨⟨m,hm,rfl⟩,large⟩)

/-- Every divergent, locally finite measure on the natural numbers whose
point masses vanish has a positive restriction admitting no Katětov map. -/
theorem nonhomogeneous (μ : Measure ℕ) (hinf : μ univ = ⊤)
    (atoms : ∀ n, μ {n} ≠ ⊤) (tall : Tendsto (fun n : ℕ => μ {n}) atTop (𝓝 0)) :
    ∃ A : Set ℕ, μ A = ⊤ ∧ ¬ ∃ f : ℕ → ℕ, (∀ n, f n ∈ A) ∧
      ∀ B : Set ℕ, B ⊆ A → μ B ≠ ⊤ → μ (f ⁻¹' B) ≠ ⊤ := by
  classical
  have first (j e : ℕ) : ∃ N : ℕ, ↑((j+1)*(e+1)) < μ (Iio N) := by
    obtain ⟨N,_,h⟩ := high_tail μ hinf atoms 0 ((j+1)*(e+1))
    exact ⟨N,by rwa [show Ico 0 N = Iio N by ext n; simp] at h⟩
  choose N hN using first
  let delta (j : ℕ) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞)^j
  have late (j e : ℕ) : ∃ L : ℕ, e ≤ L ∧ ∀ n ≥ L, μ {n} ≤ delta j / ((N j e : ℝ≥0∞) + 1) := by
    have hd : 0 < delta j / ((N j e : ℝ≥0∞) + 1) := by
      apply ENNReal.div_pos
      · exact pow_ne_zero _ (by norm_num : (1/2 : ℝ≥0∞) ≠ 0)
      · finiteness
    obtain ⟨l,hl⟩ := eventually_atTop.mp (tall.eventually_lt_const hd)
    exact ⟨max l e,le_max_right ..,fun n hn => (hl n ((le_max_left ..).trans hn)).le⟩
  choose L hLe tiny using late
  choose H hH heavy using fun j e => high_tail μ hinf atoms (L j e) j
  let h : ℕ → ℕ := Nat.rec 0 (fun j e => H j e)
  have succ (j : ℕ) : h (j+1) = H j (h j) := rfl
  have hm : StrictMono h := strictMono_nat_of_lt_succ fun j => (hLe j (h j)).trans_lt (hH j _)
  let A : Set ℕ := ⋃ j, Ico (L j (h j)) (h (j+1))
  have largeA : μ A = ⊤ := by
    by_contra bad
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt bad
    have hh := heavy j (h j)
    exact (hj.trans hh).not_ge (measure_mono (subset_iUnion (fun t => Ico (L t (h t)) (h (t+1))) j))
  refine ⟨A,largeA,?_⟩
  rintro ⟨f,into,reduction⟩
  let ν := μ.map f
  have map (s : Set ℕ) : ν s = μ (f ⁻¹' s) := Measure.map_apply (measurable_of_countable f) (MeasurableSet.of_discrete)
  have small (s : Set ℕ) (hs : μ s ≠ ⊤) : ν s ≠ ⊤ := by
    rw [map]
    have eq : f ⁻¹' s = f ⁻¹' (s ∩ A) := by ext x; simp [into x]
    rw [eq]
    exact reduction _ inter_subset_right (ne_top_of_le_ne_top hs (measure_mono inter_subset_left))
  obtain ⟨k,uniform⟩ := uniform_bound μ ν small
  obtain ⟨K,hK⟩ := singleton_bound μ ν atoms tall small k uniform
  let j := max K k
  let e : ℕ := h j
  let T := tailImage f (N j e) e
  have tc := tailImage_card f (N j e) e
  have fine : ∀ t ∈ T, μ {t} ≤ delta j / ((N j e : ℝ≥0∞) + 1) := by
    intro t ht
    obtain ⟨⟨m,_,rfl⟩,et⟩ := (tailImage_mem f (N j e) e t).1 ht
    obtain ⟨r,hr⟩ := mem_iUnion.mp (into m)
    apply tiny
    by_cases eq : r = j
    · subst r; exact hr.1
    · by_cases lt : r < j
      · exact False.elim ((not_lt_of_ge et) (hr.2.trans_le (hm.monotone (Nat.succ_le_of_lt lt))))
      · exact (hH j e).le.trans ((hm.monotone (by omega : j+1 ≤ r)).trans ((hLe r _).trans hr.1))
  have massT : μ (T : Set ℕ) ≤ delta j := by
    calc
      _ ≤ (T.card : ℝ≥0∞) * (delta j / ((N j e : ℝ≥0∞)+1)) := finite_bound μ _ fine
      _ ≤ ((N j e : ℝ≥0∞)+1) * (delta j / ((N j e : ℝ≥0∞)+1)) := by
        gcongr; exact (Nat.cast_le.mpr tc).trans (le_self_add)
      _ = _ := ENNReal.mul_div_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.one_ne_top⟩)
  have smallT : ν T ≤ k := uniform _ (massT.trans
    (pow_le_pow_right_of_le_one' (by norm_num : (1/2 : ℝ≥0∞) ≤ 1) (le_max_right K k)))
  have smallHead : ν (Iio e) ≤ (Nat.cast e : ℝ≥0∞) * Nat.cast K := by
    simpa using finite_bound ν (Finset.range e) (fun n _ => hK n)
  have cover := tailImage_cover f (N j e) e
  have upper : μ (Iio (N j e)) ≤ (Nat.cast e : ℝ≥0∞)* Nat.cast K + Nat.cast k := by
    calc
      _ ≤ μ (f ⁻¹' (Iio e ∪ (T : Set ℕ))) := measure_mono cover
      _ = _ := (map _).symm
      _ ≤ ν (Iio e) + ν T := measure_union_le _ _
      _ ≤ _ := add_le_add smallHead smallT
  have bound : e*K+k ≤ (j+1)*(e+1) := by
    have hk : k ≤ j := le_max_right ..; have hKj : K ≤ j := le_max_left ..
    nlinarith [Nat.mul_le_mul_left e hKj]
  have impossible := (hN j e).trans_le upper
  exact (not_lt_of_ge (show (Nat.cast e : ℝ≥0∞)* Nat.cast K + Nat.cast k ≤ ((j+1)*(e+1) : ℕ) by exact_mod_cast bound)) impossible

end SummableRestrictions

end

section

namespace SummableRestrictions
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
open Classical

def weightMeasure (w : ℕ → ℝ≥0) : Measure ℕ :=
  Measure.sum fun n => (w n : ℝ≥0∞) • Measure.dirac n

def weight (w : ℕ → ℝ≥0) (S : Set ℕ) : ℝ≥0∞ :=
  ∑' n, if n ∈ S then (w n : ℝ≥0∞) else 0

theorem weight_apply (w : ℕ → ℝ≥0) (S : Set ℕ) : weightMeasure w S = weight w S := by
  rw [weightMeasure,Measure.sum_apply _ MeasurableSet.of_discrete,weight]
  apply tsum_congr
  intro n
  simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,smul_eq_mul]
  by_cases hn : n ∈ S <;> simp [hn]

theorem atom_weight (w : ℕ → ℝ≥0) (n : ℕ) : weightMeasure w {n} = w n := by
  rw [weight_apply,weight]
  simp

/-- No tall summable ideal is Katětov-homogeneous. The weights need not be
given in decreasing order. The map ranges in the positive restriction. -/
theorem tall_summable (w : ℕ → ℝ≥0) (inf : (∑' n, (w n : ℝ≥0∞)) = ⊤)
    (tall : Tendsto w atTop (𝓝 0)) :
    ∃ A : Set ℕ, weight w A = ⊤ ∧ ¬ ∃ f : ℕ → ℕ, (∀ n, f n ∈ A) ∧
      ∀ B : Set ℕ, B ⊆ A → weight w B ≠ ⊤ → weight w (f ⁻¹' B) ≠ ⊤ := by
  have univ : weightMeasure w Set.univ = ⊤ := by simpa [weight_apply,weight] using inf
  have atoms (n : ℕ) : weightMeasure w {n} ≠ ⊤ := by rw [atom_weight]; exact ENNReal.coe_ne_top
  have tn : Tendsto (fun n => weightMeasure w {n}) atTop (𝓝 0) := by
    simp_rw [atom_weight]
    exact_mod_cast ENNReal.continuous_coe.continuousAt.tendsto.comp tall
  simpa only [weight_apply] using nonhomogeneous (weightMeasure w) univ atoms tn

end
end SummableRestrictions

end
