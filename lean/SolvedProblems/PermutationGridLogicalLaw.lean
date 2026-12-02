module

public import SolvedProblems.PermutationTwoOrderLanguage
public import SolvedProblems.PermutationRetainedRecurrent
public import SolvedProblems.AtomicPermutationGrids
public import SolvedProblems.PermutationSumSchedule
public import SolvedProblems.PermutationSumProducts
public import SolvedProblems.PermutationSumRatios
public import SolvedProblems.PermutationSumGrowth

@[expose] public section

open AtomicGrowth Finset Filter
open scoped Topology

namespace PermutationLimit

/-- Starting with every recurrent permutation, the actual augmented base
has exactly the recurrent level after every peak. Its sum closure has
the paper's growth rate, yet fails Mathlib's first-order limit law.
Quantifier depth two is optimal even on this one class. -/
theorem sumClosed_logical_gap (M : ℕ → ℕ → GridMatrix)
    (peaks : ∀ w : ℕ,4105≤w → ∀ h≥4,Tendsto (growth (M w h).permutations) atTop (𝓝 (9*(w:ℝ))))
    (counts : ∀ w : ℕ,4105≤w → ∀ n,0<n →
      (level (recurrentClass (fun h => (M w h).permutations)) n).card ≤
        512*8^n*n^2*(n+2).choose 2*(w+513)^(n-1)) :
    ∃ (w : ℕ) (B A : Class) (t : ℕ → ℕ), 4105≤w ∧
      recurrentClass (fun h => (M w h).permutations) ⊆ B ∧ Hereditary B ∧
      StrictMono t ∧ (∀ i,level B (t i+1)=level (recurrentClass (fun h => (M w h).permutations)) (t i+1)) ∧
      A=sumHull B ∧ (∀ u∈A,IsPerm u) ∧ Hereditary A ∧ SumClosed A ∧
      (∃ u,IsPerm u ∧ u∉A) ∧ (∀ n,(level A n).Nonempty) ∧
      Tendsto (growth A) atTop (𝓝 (17*(w:ℝ)/2)) ∧ ¬ TwoOrders.LimitLaw A ∧
      (¬ ∃ p : ℝ,Tendsto (TwoOrders.sentenceProbability A TwoOrders.firstSentence) atTop (𝓝 p)) ∧
      (∀ φ,TwoOrders.depth φ≤1 → ∃ b : Bool,∀ n,0<n →
          TwoOrders.sentenceProbability A φ n = if b then 1 else 0) := by
  classical
  obtain ⟨w,wb,scale⟩ := choose_weight_scale
  let D (h) := (M w h).permutations
  let Q := recurrentClass D
  have herD (h) : Hereditary (D h) := GridMatrix.permutations_hereditary _
  have g : GridFacts w D Q := ⟨fun h _ => herD h,peaks w wb,fun _ => Iff.rfl,counts w wb⟩
  have herQ : Hereditary Q := recurrentClass_hereditary (fun h _ => herD h)
  have realQ : ∀ u∈Q,IsPerm u := by
    intro u hu
    obtain ⟨i,p,hp,rfl⟩ := (show ∃ᶠ i in atTop,u∈D i from hu).exists
    exact standard_perm hp.1
  let L := 17*(w:ℝ)/2
  have wbig : (4105:ℝ)≤w := by exact_mod_cast wb
  have lp : 1<L := by dsimp [L]; linarith
  have lg : L<9*(w:ℝ) := by dsimp [L]; linarith
  have pos : 0<L := by linarith
  choose make good using retained_stage g lp lg
  obtain ⟨B,t,her,per,one,ht,small,high,subQ,afterPeak⟩ :=
    retained_with_recurrent pos herQ realQ (scale (fun n => (level Q n).card) g.count) make good
  let A := sumHull B
  have hper : ∀ u∈A, IsPerm u := sumHull_perms per
  have hher : Hereditary A := sumHull_hereditary _
  have closed : SumClosed A := sumHull_closed per
  have h1 : [0] ∈ A := in_sumHull singleton_perm one
  have an (n) : (level A n).Nonempty := by
    induction n with
    | zero =>
      exact ⟨[],mem_level.mpr ⟨List.Perm.refl _,rfl,[],by simp,Contains.refl (List.Perm.refl [])⟩⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨hp,len,hA⟩ := mem_level.mp hu
      exact ⟨prepend u,mem_level.mpr ⟨direct_perm singleton_perm hp,by simp [len],closed _ h1 _ hA⟩⟩
  let a (n) := ((level A n).card:ℝ)
  have ap (n) : 0<a n := by dsimp [a]; exact_mod_cast card_pos.mpr (an n)
  have max_count (n) (hn : 0<n) : a n ≤ (level B n).card+weight L n/8192 :=
    (show a n ≤ (products (level B) n).card by dsimp [a,A]; exact_mod_cast card_le_card (hull_products her per n)).trans
      (products_weight_bound pos small n hn)
  have hi (i) : weight L (t i)/2048 ≤ a (t i) := by
    apply (high i).trans
    dsimp [a]
    exact_mod_cast card_le_card (show level B (t i) ⊆ level A (t i) from fun u hu => by
      obtain ⟨hp,len,hm⟩ := mem_level.mp hu
      exact mem_level.mpr ⟨hp,len,in_sumHull hp hm⟩)
  have lo (i) : a (t i+1) ≤ 3*weight L (t i+1)/16384 := by
    have low := scale (fun n => (level Q n).card) g.count (t i+1) (Nat.zero_lt_succ _)
    rw [←afterPeak i] at low
    linarith only [max_count (t i+1) (Nat.zero_lt_succ _),low]
  have no := ratios_no_limit pos ap ht.tendsto_atTop hi lo
  have upper (n) (hn : 0<n) : ((level A n).card:ℝ) ≤ L^n := by
    have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have wbd : weight L n ≤ L^n := by
      unfold weight
      apply div_le_self (pow_nonneg pos.le _)
      nlinarith only [nr,sq_nonneg ((n:ℝ)-1)]
    change a n ≤ _
    linarith only [max_count n hn,small n hn,wbd,(weight_pos pos hn).le]
  have nonconv : ¬ ∃ x : ℝ,Tendsto (TwoOrders.sentenceProbability A TwoOrders.firstSentence) atTop (𝓝 x) := by
    rw [TwoOrders.firstSentence_probability]
    rintro ⟨x,hx⟩
    exact no ⟨x,(hx.comp (strictMono_nat_of_lt_succ (f:=fun n : ℕ => n+1) (fun i => by simp)).tendsto_atTop).congr
      (fun n => sumClosed_probability hher closed h1 n)⟩
  refine ⟨w,B,A,t,wb,subQ,her,ht,afterPeak,rfl,hper,hher,closed,?_,an,
    growth_from_peaks closed an pos upper ht.tendsto_atTop hi,fun h => nonconv (h _),nonconv,
    TwoOrders.rank_one_uniform an⟩
  · by_contra all
    push Not at all
    have te : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    apply no
    refine ⟨0,(tendsto_inv_atTop_zero.comp te).congr ?_⟩
    intro n
    change ((n:ℝ)+1)⁻¹ = ((level A n).card:ℝ)/(level A (n+1)).card
    rw [full_level all,full_level all,Nat.factorial_succ]
    push_cast
    field_simp [Nat.factorial_ne_zero]

end PermutationLimit
