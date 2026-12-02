module

public import SolvedProblems.PermutationSumWeights
public import SolvedProblems.AtomicGrowthStages

@[expose] public section

open AtomicGrowth Filter Finset
open scoped Topology

namespace PermutationLimit

structure Retained where
  valley : ℕ
  peak : ℕ
  members : Class

structure RetainedSpec (Q : Class) (L : ℝ) (last : ℕ) (s : Retained) : Prop where
  after : last+1<s.valley
  gap : s.valley<s.peak
  hereditary : Hereditary s.members
  perms : ∀ w ∈ s.members, IsPerm w
  cutoff : ∀ w ∈ s.members, w.length ≤ s.peak
  small : ∀ n ≤ s.valley, level s.members n ⊆ level Q n
  control : ∀ n, s.valley<n → ((level s.members n).card:ℝ) ≤ weight L n /1024
  many : weight L s.peak /2048 ≤ (level s.members s.peak).card

theorem retained_stage {w D Q} (g : GridFacts w D Q) {L : ℝ} (large : 1<L)
    (gap : L<9*(w:ℝ)) (last : ℕ) : ∃ s, RetainedSpec Q L last s := by
  classical
  have dinv := tendsto_pow_const_mul_const_pow_of_lt_one 2 (inv_nonneg.mpr (by linarith : 0≤L))
    (inv_lt_one_of_one_lt₀ large)
  have fl := dinv.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2048))
  obtain ⟨v,hv⟩ := eventually_atTop.mp fl
  let m := max (last+2) v
  obtain ⟨h,hh,hs⟩ := grid_small g m
  let P (n : ℕ) := m<n ∧ weight L n/1024 ≤ (level (D h) n).card
  have ex : ∃ n, P n := by
    have he := (g.peak h hh).eventually (eventually_gt_nhds gap)
    obtain ⟨n,hn,mg⟩ := ((eventually_gt_atTop m).and he).exists
    have np : 0<n := (Nat.zero_le _).trans_lt hn
    have hh' := pow_le_pow_left₀ (by linarith : 0≤L) mg.le n
    unfold growth at hh'
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) np.ne'] at hh'
    have nr : (1:ℝ)≤n := by exact_mod_cast np
    have h1 : weight L n≤L^n := by
      unfold weight
      apply div_le_self (by positivity : 0≤L^n)
      nlinarith [sq_nonneg ((n:ℝ)-1)]
    exact ⟨n,hn,(show weight L n/1024 ≤ weight L n by linarith [(weight_pos (by linarith : 0<L) np).le]).trans (h1.trans hh')⟩
  let p := Nat.find ex
  obtain ⟨mp,ge⟩ := Nat.find_spec ex
  change m<p at mp
  change weight L p/1024 ≤ (level (D h) p).card at ge
  let c := weight L p/1024
  obtain ⟨F,hsub,card⟩ := Finset.exists_subset_card_eq (s:=level (D h) p) (Nat.floor_le_of_le ge)
  let A : Class := {u | IsPerm u ∧ u ∈ D h ∧ (u.length<p ∨ u∈F)}
  have bound (u) (hu : u ∈ A) : u.length≤p := hu.2.2.elim (·.le) (fun hb => (mem_level.mp (hsub hb)).2.1.le)
  have big : 2 ≤ c := by
    have ep := hv p ((le_max_right (last+2) v).trans mp.le)
    change (p:ℝ)^2*(L⁻¹)^p < 1/2048 at ep
    rw [inv_pow,← div_eq_mul_inv] at ep
    have hL : 0<L := by linarith
    have h' := (div_lt_iff₀ (pow_pos hL _)).mp ep
    change 2 ≤ (L^p/(p:ℝ)^2)/1024
    apply (le_div_iff₀ (by norm_num)).mpr
    apply (le_div_iff₀ (by have pp : 0<p := (Nat.zero_le _).trans_lt mp; positivity)).mpr
    linarith
  have top : level A p=F := by
    ext u; constructor
    · intro hu
      obtain ⟨_,hn,_,_,lt|f⟩ := mem_level.mp hu
      · omega
      · exact f
    · intro f
      obtain ⟨hp,len,hd⟩ := mem_level.mp (hsub f)
      exact mem_level.mpr ⟨hp,len,hp,hd,Or.inr f⟩
  refine ⟨⟨m,p,A⟩,(show last+1<m from (by have := le_max_left (last+2) v; omega)),
    mp,?_,fun _ hu => hu.1,bound,?_,?_,?_⟩
  · rintro u hu _ ⟨z,hz,rfl⟩
    have hp := standard_perm (hz.nodup (hu.1.nodup_iff.mpr List.nodup_range))
    refine ⟨hp,g.hereditary h hh _ hu.2.1 _ ⟨z,hz,rfl⟩,?_⟩
    by_cases lt : z.length<p
    · exact Or.inl (by simpa using lt)
    · have e := hz.eq_of_length_le ((bound _ hu).trans (by omega))
      rw [e,standard_of_perm hu.1]
      exact hu.2.2
  · intro n hn u hu
    obtain ⟨hp,el,hm⟩ := mem_level.mp hu
    have hit := hs _ hm.2.1 hp _ (List.Sublist.refl _) (el.trans_le hn)
    simpa [standard_of_perm hp,el] using hit
  · intro n mn
    rcases lt_trichotomy n p with np|rfl|pn
    · have notp := Nat.find_min ex np
      have small : ((level (D h) n).card:ℝ) < weight L n/1024 := by
        by_contra! no
        exact notp ⟨mn,no⟩
      apply le_trans _ small.le
      exact_mod_cast card_le_card (show level A n ⊆ level (D h) n from fun u hu => by
        obtain ⟨up,len,hm⟩ := mem_level.mp hu
        exact mem_level.mpr ⟨up,len,hm.2.1⟩)
    · rw [top,card]
      exact Nat.floor_le (by linarith : 0≤c)
    · have empty : level A n=∅ := eq_empty_iff_forall_notMem.mpr (fun u hu => by
        obtain ⟨_,len,hm⟩ := mem_level.mp hu
        exact pn.not_ge (len ▸ bound _ hm))
      rw [empty]; simp only [card_empty,Nat.cast_zero]
      exact div_nonneg (weight_pos (by linarith) ((Nat.zero_le _).trans_lt mn)).le (by norm_num)
  · rw [top,card]
    have hb := Nat.lt_floor_add_one c
    change weight L p/2048 ≤ (⌊c⌋₊:ℝ)
    dsimp [c] at big hb
    linarith

end PermutationLimit
