module

public import SolvedProblems.PermutationSumWeights
public import SolvedProblems.PermutationFirstMinimum

@[expose] public section

open AtomicGrowth Finset

namespace PermutationLimit

/-- Patterns of finite direct sums of members of B. -/
def sumHull (B : Class) : Class :=
  {u | ∃ bs : List Word, (∀ b ∈ bs, b∈B) ∧ Contains u (blocks bs)}

theorem sumHull_hereditary (B : Class) : Hereditary (sumHull B) := by
  rintro w ⟨bs,hb,hw⟩ u hu
  exact ⟨bs,hb,hu.trans hw⟩

theorem sumHull_perms {B : Class} (hp : ∀ w∈B, IsPerm w) : ∀ w ∈ sumHull B, IsPerm w := by
  rintro _ ⟨bs,hb,z,hz,rfl⟩
  exact standard_perm (hz.nodup ((blocks_perm _ (fun a ha => hp _ (hb _ ha))).nodup_iff.mpr List.nodup_range))

theorem sumHull_closed {B : Class} (hp : ∀ w∈B, IsPerm w) : SumClosed (sumHull B) := by
  rintro _ ⟨xs,hx,u,hu,rfl⟩ _ ⟨ys,hy,v,hv,rfl⟩
  refine ⟨xs++ys,fun b hb => (List.mem_append.mp hb).elim (hx b) (hy b),?_⟩
  rw [blocks_append]
  let x := blocks xs
  refine ⟨u++v.map (x.length+·),hu.append (hv.map _),?_⟩
  have per := blocks_perm xs (fun b hb => hp _ (hx _ hb))
  have sep : ∀ a∈u, ∀ b∈v.map (x.length+·), a<b := by
    intro a ha b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    exact lt_of_lt_of_le (List.mem_range.mp (per.mem_iff.mp (hu.subset ha))) (Nat.le_add_right ..)
  rw [standard_append _ _ sep,standard_shift]

theorem in_sumHull {B : Class} {w : Word} (hp : IsPerm w) (hw : w∈B) : w ∈ sumHull B :=
  ⟨[w],by simpa using (show w∈B from hw),block_contains (xs:=[w]) (by simp) hp⟩

theorem hull_products {B : Class} (hb : Hereditary B) (hp : ∀ w∈B, IsPerm w) (n : ℕ) :
    level (sumHull B) n ⊆ products (level B) n := by
  intro u hu
  obtain ⟨_,len,bs,hm,z,hz,rfl⟩ := mem_level.mp hu
  have hs (b) (h : b∈bs) (q : Word) (hq : q.Sublist b) (_ : q.length≤n) (_ : q≠[]) :
      standard q ∈ level B q.length := by
    have bmem := hm _ h
    exact mem_level.mpr ⟨standard_perm (hq.nodup ((hp _ bmem).nodup_iff.mpr List.nodup_range)),
      length_standard _,hb _ bmem _ ⟨q,hq,rfl⟩⟩
  have lz : z.length=n := by simpa using len
  simpa [lz] using products_suffix bs (fun b h => hp _ (hm _ h)) hs z hz lz.le

theorem products_recurrence (Q : ℕ → Finset Word) (n : ℕ) :
    (products Q (n+1)).card ≤ (Q (n+1)).card +
      ∑ i : Fin n, (Q (i.val+1)).card*(products Q (n-i.val)).card := by
  classical
  let T (i : Fin (n+1)) := ((Q (i.val+1)) ×ˢ products Q (n-i.val)).image (fun v => direct v.1 v.2)
  have h : (products Q (n+1)).card ≤ ∑ i : Fin (n+1), (Q (i.val+1)).card*(products Q (n-i.val)).card := by
    rw [products]
    exact (card_biUnion_le (s:=univ) (t:=T)).trans (sum_le_sum (fun i _ => card_image_le.trans (card_product _ _).le))
  rw [Fin.sum_univ_castSucc] at h
  simpa [products,Nat.add_comm] using h

theorem products_weight_bound {L : ℝ} (pos : 0<L) {Q : ℕ → Finset Word}
    (small : ∀ n, 0<n → ((Q n).card:ℝ) ≤ weight L n/512) (n : ℕ) (hn : 0<n) :
    ((products Q n).card:ℝ) ≤ (Q n).card + weight L n/8192 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have term (i : Fin n) : (Q (i.val+1)).card*(↑(products Q (n-i.val)).card:ℝ) ≤
        (1/512*(1/512+1/8192))*(weight L (i.val+1)*weight L (n-i.val)) := by
      have jp := Nat.sub_pos_of_lt i.isLt
      have bound := ih (n-i.val) (by omega) jp
      have right : ((products Q (n-i.val)).card:ℝ) ≤ weight L (n-i.val)*(1/512+1/8192) := by
        linarith [small _ jp]
      exact (mul_le_mul (small _ (Nat.zero_lt_succ _)) right (Nat.cast_nonneg _)
        (div_nonneg (weight_pos pos (Nat.zero_lt_succ _)).le (by norm_num))).trans_eq (by ring)
    have hrec : ((products Q (n+1)).card:ℝ) ≤ (Q (n+1)).card +
        ∑ i : Fin n, (Q (i.val+1)).card*(↑(products Q (n-i.val)).card:ℝ) := by
      exact_mod_cast products_recurrence Q n
    have hsum := sum_le_sum (s:=univ) (fun i _ => term i)
    rw [←mul_sum] at hsum
    have hconv := mul_le_mul_of_nonneg_left (weight_convolution pos n)
      (by norm_num : (0:ℝ)≤1/512*(1/512+1/8192))
    linarith only [hrec,hsum,hconv,(weight_pos pos (Nat.zero_lt_succ n)).le]

end PermutationLimit
