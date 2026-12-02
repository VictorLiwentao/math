module

public import SolvedProblems.PermutationSumSchedule

@[expose] public section

open AtomicGrowth Finset Filter
open scoped Topology

namespace PermutationLimit

/-- The exact manuscript union keeps all recurrent permutations from the
outset. Its levels just after a peak coincide with the recurrent levels. -/
theorem retained_with_recurrent {Q : Class} {L : ℝ} (pos : 0<L)
    (herQ : Hereditary Q) (realQ : ∀ w∈Q,IsPerm w)
    (small : ∀ n, 0<n → ((level Q n).card:ℝ) ≤ weight L n /16384)
    (make : ℕ → Retained) (good : ∀ n, RetainedSpec Q L n (make n)) :
    ∃ (B : Class) (t : ℕ → ℕ), Hereditary B ∧ (∀ w ∈ B, IsPerm w) ∧
      [0] ∈ B ∧ StrictMono t ∧
      (∀ n, 0<n → ((level B n).card:ℝ) ≤ weight L n /512) ∧
      (∀ i, weight L (t i)/2048 ≤ (level B (t i)).card) ∧
      Q ⊆ B ∧ (∀ i, level B (t i+1)=level Q (t i+1)) := by
  classical
  let s := retainSchedule make
  let B : Class := {w | w∈Q ∨ ∃ i,w∈(s i).members}
  have spec (i) : ∃ l, RetainedSpec Q L l (s i) := by
    cases i with
    | zero => exact ⟨_,good 0⟩
    | succ k => exact ⟨_,good (s k).peak⟩
  have step (i) : (s i).peak+1 < (s (i+1)).valley := (good (s i).peak).after
  have pm : StrictMono fun i => (s i).peak := strictMono_nat_of_lt_succ fun i => by
    obtain ⟨l,h⟩ := spec (i+1)
    exact (Nat.lt_succ_self _).trans ((step i).trans h.gap)
  have vm : StrictMono fun i => (s i).valley := strictMono_nat_of_lt_succ fun i => by
    obtain ⟨l,h⟩ := spec i
    exact h.gap.trans ((Nat.lt_succ_self _).trans (step i))
  have idle (n) (i) (h : ¬((s i).valley<n ∧ n≤(s i).peak)) :
      level (s i).members n ⊆ level Q n := by
    obtain ⟨_,g⟩ := spec i
    by_cases low : n≤(s i).valley
    · exact g.small n low
    · intro w hw
      obtain ⟨_,len,mem⟩ := mem_level.mp hw
      exact (h ⟨by omega,len ▸ g.cutoff w mem⟩).elim
  have disj (n i j) (hi : (s i).valley<n ∧ n≤(s i).peak)
      (hj : (s j).valley<n ∧ n≤(s j).peak) : i=j := by
    wlog he : i≤j generalizing i j
    · exact (this j i hj hi (by omega)).symm
    by_contra neq
    have reach := vm.monotone (show i+1≤j by omega)
    have := step i; omega
  have subB (i n) : level (s i).members n ⊆ level B n := by
    intro w hw
    obtain ⟨hp,len,h⟩ := mem_level.mp hw
    exact mem_level.mpr ⟨hp,len,Or.inr ⟨i,h⟩⟩
  have hered : Hereditary B := by
    rintro v (hv|⟨i,hv⟩) u hu
    · exact Or.inl (herQ _ hv _ hu)
    · obtain ⟨_,g⟩ := spec i
      exact Or.inr ⟨i,g.hereditary _ hv _ hu⟩
  have high (i) : weight L (s i).peak/2048 ≤ (level B (s i).peak).card := by
    obtain ⟨_,g⟩ := spec i
    exact g.many.trans (by exact_mod_cast card_le_card (subB i _))
  refine ⟨B,fun i => (s i).peak,hered,?_,?_,pm,?_,high,fun _ h => Or.inl h,?_⟩
  · rintro w (hw|⟨i,hw⟩)
    · exact realQ _ hw
    · obtain ⟨_,g⟩ := spec i
      exact g.perms _ hw
  · obtain ⟨_,g⟩ := spec 0
    have pp := (Nat.zero_le _).trans_lt g.gap
    have wn := (div_pos (weight_pos pos pp) (by norm_num : (0:ℝ)<2048)).trans_le (high 0)
    have non : 0<(level B (s 0).peak).card := by exact_mod_cast wn
    obtain ⟨w,hw⟩ := card_pos.mp non
    obtain ⟨hp,len,hm⟩ := mem_level.mp hw
    have mem : 0∈w := hp.mem_iff.mpr (List.mem_range.mpr (len ▸ pp))
    exact hered _ hm _ ⟨[0],List.singleton_sublist.mpr mem,rfl⟩
  · intro n hn
    by_cases ex : ∃ i, (s i).valley<n ∧ n≤(s i).peak
    · obtain ⟨i,hi⟩ := ex
      have subs : level B n ⊆ level Q n ∪ level (s i).members n := by
        intro w hw
        obtain ⟨hp,len,(hq|⟨j,hm⟩)⟩ := mem_level.mp hw
        · exact mem_union_left _ (mem_level.mpr ⟨hp,len,hq⟩)
        have hit := mem_level.mpr ⟨hp,len,hm⟩
        by_cases e : j=i
        · subst j; exact mem_union_right _ hit
        · exact mem_union_left _ (idle n j (fun hj => e (disj n j i hj hi)) hit)
      obtain ⟨_,g⟩ := spec i
      have count : ((level B n).card:ℝ) ≤ ((level Q n).card:ℝ)+(level (s i).members n).card := by
        exact_mod_cast (card_le_card subs).trans (card_union_le _ _)
      linarith [small n hn,g.control n hi.1,(weight_pos pos hn).le]
    · have incl : level B n ⊆ level Q n := by
        rintro w hw
        obtain ⟨hp,len,(hq|⟨i,hm⟩)⟩ := mem_level.mp hw
        · exact mem_level.mpr ⟨hp,len,hq⟩
        exact idle n i (fun hi => ex ⟨i,hi⟩) (mem_level.mpr ⟨hp,len,hm⟩)
      exact (show ((level B n).card:ℝ) ≤ (level Q n).card by exact_mod_cast card_le_card incl).trans
        (by linarith [small n hn,(weight_pos pos hn).le])
  · intro i
    have incl : level B ((s i).peak+1) ⊆ level Q ((s i).peak+1) := by
      intro w hw
      obtain ⟨hp,len,(hq|⟨j,hm⟩)⟩ := mem_level.mp hw
      · exact mem_level.mpr ⟨hp,len,hq⟩
      apply idle _ j _ (mem_level.mpr ⟨hp,len,hm⟩)
      rintro ⟨hj,hk⟩
      by_cases e : j ≤ i
      · have := pm.monotone e; omega
      · have := vm.monotone (show i+1≤j by omega)
        have := step i; omega
    apply Finset.Subset.antisymm incl
    intro w hw
    obtain ⟨hp,hlen,hq⟩ := mem_level.mp hw
    exact mem_level.mpr ⟨hp,hlen,Or.inl hq⟩

end PermutationLimit
