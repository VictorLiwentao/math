import DMM.Torsion

/-! Simultaneous invariance of the finite affine levels and the infinite
union obtained by taking all depths in the first backward orbit. -/
noncomputable section
namespace DMM
open Set Function

variable {K : Type*} [Field K] [CharZero K] {i : K}

lemma lat_level_invariant {j : K} (hj : j^2 = -1)
    (hc : Function.Commute (latPair i) (latPair j))
    {n : ℕ} {x : K} (hx : x ∈ latLevel i n) :
    b j x 1 ≠ 0 ∧ latRatio j x ∈ latLevel i n := by
  apply (lat_level_norm hj n).mp
  rw [hc.iterate_left n (x,1)]
  change ((latPair i)^[n] (x,1)).1 = 0 at hx
  simp only [latPair,a]
  rw [hx,zero_mul]

theorem lat_level_both (hi : i^2 = -1) {n : ℕ} {x : K} (hx : x ∈ latLevel i n) :
    (b i x 1 ≠ 0 ∧ latRatio i x ∈ latLevel i n) ∧
    (b (-i) x 1 ≠ 0 ∧ latRatio (-i) x ∈ latLevel i n) := by
  refine ⟨lat_level_invariant hi (fun _ => rfl) hx,?_⟩
  exact lat_level_invariant (by rw [neg_sq,hi]) (lat_commute hi) hx

/-- Surjectivity of the first map on the union, together with a nonzero
point of depth one, rules out finiteness. -/
theorem lat_union_infinite [IsAlgClosed K] (hi : i^2 = -1) :
    (⋃ n : ℕ, latLevel i n).Infinite := by
  intro hf
  have hs : (⋃ n : ℕ, latLevel i n) ⊆ latRatio i '' (⋃ n : ℕ, latLevel i n) := by
    intro y hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    obtain ⟨x,hb,he⟩ := lat_preimage hi y
    exact ⟨x,mem_iUnion.mpr ⟨n+1,(lat_level_succ hi x n).mpr ⟨hb,he.symm ▸ hn⟩⟩,he⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (1-2*i) (n := 2) (by decide)
  have hn : x ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hx
    have bad : (5 : K) = 0 := by linear_combination 4*hi - (2*i+1)*hx
    norm_num at bad
  have ha : a i x 1 = 0 := by
    unfold a
    rw [hx]
    ring
  have hmem : x ∈ latLevel i 1 := ha
  obtain ⟨n,hpos,he⟩ := recurrent _ _ hf hs (mem_iUnion.mpr ⟨1,hmem⟩)
  cases n with
  | zero => omega
  | succ n =>
    have hz : latRatio i 0 = 0 := by simp [latRatio,a]
    have hzero : latRatio i x = 0 := by simp [latRatio,ha]
    rw [iterate_succ_apply,hzero,iterate_fixed hz] at he
    exact hn he.symm

end DMM
