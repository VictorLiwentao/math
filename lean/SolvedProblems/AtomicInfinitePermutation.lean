module

public import SolvedProblems.AtomicGrowth

@[expose] public section
namespace AtomicGrowth
open Filter
open scoped Topology

/-- One-line word of the first k stages of the infinite direct sum. -/
def prefixWord (s : ℕ → List Word) (k : ℕ) := blocks (stages s k)

/-- The actual patterns of a bijection on the naturals, obtained by
selecting an arbitrary subsequence of some finite initial segment. -/
def age (π : ℕ ≃ ℕ) : Class := {w | ∃ N, Contains w ((List.range N).map π)}

theorem prefixWord_prefix (s : ℕ → List Word) {k l : ℕ} (h : k≤l) :
    (prefixWord s k).IsPrefix (prefixWord s l) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold prefixWord
  rw [stages_add,blocks_append]
  exact ⟨_,rfl⟩

/-- Positive peaks force the finite direct-sum prefixes to exhaust the
positions of an infinite permutation. -/
theorem prefixWord_cofinal {s : ℕ → List Word} {L H : ℝ}
    (hH : 0<H) (ho : Oscillates (jointClass s) L H) (N : ℕ) : ∃ k,N<(prefixWord s k).length := by
  obtain ⟨n,hg,hn⟩ := ((ho (H/2) (by linarith)).2.and_eventually (eventually_gt_atTop N)).exists
  have hp : (level (jointClass s) n).Nonempty := by
    by_contra e
    have he := Finset.not_nonempty_iff_eq_empty.mp e
    have hne : (n:ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show n≠0 by omega))
    simp [growth,he,Real.zero_rpow hne] at hg
    linarith
  obtain ⟨v,hv⟩ := hp
  obtain ⟨_,hlen,k,z,hz,rfl⟩ := mem_level.mp hv
  refine ⟨k,hn.trans_le ?_⟩
  rw [←hlen,length_standard]
  exact hz.length_le

/-- Coherent finite blocks give a genuine bijection of the natural
numbers, preserving every value of every finite prefix. -/
theorem realize_prefixes {s : ℕ → List Word}
    (hp : ∀ i,∀ b∈s i, IsPerm b) (cofinal : ∀ N,∃ k,N<(prefixWord s k).length) :
    ∃ π : ℕ ≃ ℕ, ∀ k, (List.range (prefixWord s k).length).map π=prefixWord s k := by
  classical
  let idx (i : ℕ) := (cofinal i).choose
  have bound (i : ℕ) : i<(prefixWord s (idx i)).length := (cofinal i).choose_spec
  let val (i : ℕ) := (prefixWord s (idx i))[i]'(bound i)
  have stable (k i : ℕ) (hi : i<(prefixWord s k).length) :
      val i=(prefixWord s k)[i] := by
    rcases le_total (idx i) k with le|le
    · exact (prefixWord_prefix s le).getElem (bound i)
    · exact ((prefixWord_prefix s le).getElem hi).symm
  have inj : Function.Injective val := by
    intro i j he
    obtain ⟨k,hk⟩ := cofinal (max i j)
    have hi := (le_max_left i j).trans_lt hk
    have hj := (le_max_right i j).trans_lt hk
    rw [stable k i hi,stable k j hj] at he
    exact ((stages_perm hp k).nodup_iff.mpr List.nodup_range).getElem_inj.mp he
  have surj : Function.Surjective val := by
    intro y
    obtain ⟨k,hk⟩ := cofinal y
    have hy : y∈prefixWord s k := (stages_perm hp k).mem_iff.mpr (List.mem_range.mpr hk)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hy
    exact ⟨i,(stable k i hi).trans he⟩
  refine ⟨Equiv.ofBijective val ⟨inj,surj⟩,fun k => ?_⟩
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_map,List.getElem_range]
  exact stable k i hi

theorem age_of_prefixes {s : ℕ → List Word} {π : ℕ ≃ ℕ}
    (cofinal : ∀ N,∃ k,N<(prefixWord s k).length)
    (exactPrefix : ∀ k,(List.range (prefixWord s k).length).map π=prefixWord s k) :
    age π=jointClass s := by
  ext w
  constructor
  · rintro ⟨N,z,hz,he⟩
    obtain ⟨k,hk⟩ := cofinal N
    refine ⟨k,z,?_,he⟩
    change z.Sublist (prefixWord s k)
    rw [←exactPrefix]
    exact hz.trans ((List.range_sublist.mpr hk.le).map _)
  · rintro ⟨k,hk⟩
    refine ⟨(prefixWord s k).length,?_⟩
    rw [exactPrefix]
    exact hk

end AtomicGrowth
