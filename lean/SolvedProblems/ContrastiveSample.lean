module

public import SolvedProblems.ContrastiveColumns

@[expose] public section
namespace RobustTelltales.Columns
open Finset MemorylessOracle

def fits (L : ℕ → Set ℕ) (p n : List ℕ) (i : ℕ) :=
  (∀ x ∈ p, x ∈ L i) ∧ (∀ x ∈ n, x ∉ L i)

def sampleBound (p n : List ℕ) :=
  let m := max (top p) (top n)
  2 * Nat.pair (m+1) (m+1) + 2*(m+1)+2

theorem strict_trial {hit : ℕ → ℕ → Bool} {e t : ℕ} (ok : hit e t = true) {q : ℕ} (pos : 0 < q) :
    language hit q (trial e t) ⊂ language hit q (base e) := by
  obtain ⟨es,et,on⟩ := trial_parts hit e t
  rw [base_eq]
  have co : owner hit (trial e t) = base e := by simp [owner,on,ok,es]
  refine ⟨fun x hx => co ▸ hx.1,?_⟩
  intro sub
  have baseMem : entry (base e) t 0 ≠ marker (base e) := by
    intro eq
    have z := congrArg (fun n : ℕ => n.unpair.2) eq
    simp [entry,marker] at z
  have mem := sub (a:=entry (base e) t 0) baseMem
  apply mem.2
  simp only [extra,on,ok,ite_true,co,et]
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr pos,rfl⟩

theorem bound_stage {hit : ℕ → ℕ → Bool} {e t : ℕ} (ok : hit e t = true) {q : ℕ} (pos : 0 < q)
    {T : Finset ℕ} (tell : Tell q (language hit q) (base e) T) {b : ℕ} (bd : ∀ x ∈ T,x ≤ b) : t ≤ b := by
  classical
  obtain ⟨es,et,on⟩ := trial_parts hit e t
  have co : owner hit (trial e t) = base e := by simp [owner,on,ok,es]
  have many := tell.2 _ (strict_trial ok pos)
  obtain ⟨x,xt⟩ := Finset.card_pos.mp (pos.trans_le many)
  obtain ⟨xt,hm⟩ := Finset.mem_filter.mp xt
  have bn := tell.1 xt
  rw [base_eq] at bn
  have inBlock : x ∈ extra hit q (trial e t) := by
    by_contra bad
    exact hm ⟨co.symm ▸ bn,bad⟩
  simp only [extra,on,ok,ite_true,co,et] at inBlock
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp inBlock
  exact (Nat.left_le_pair t a).trans ((Nat.le_succ _).trans ((Nat.right_le_pair _ _).trans (bd _ xt)))

/-- If a sample uses the exceptional block, a negative example reveals its
machine and stage. Otherwise the base support has the same trace. -/
theorem finite_search {hit : ℕ → ℕ → Bool} (q : ℕ) (p n : List ℕ) :
    (∃ i, fits (language hit q) p n i) ↔ ∃ i < sampleBound p n, fits (language hit q) p n i := by
  classical
  refine ⟨?_,fun ⟨i,_,h⟩ => ⟨i,h⟩⟩
  rintro ⟨i,keep,drop⟩
  let M := max (top p) (top n)
  have pn {x} (h : x ∈ p) : x ≤ M := (le_top h).trans (le_max_left ..)
  have nn {x} (h : x ∈ n) : x ≤ M := (le_top h).trans (le_max_right ..)
  have small {x} (h : x ≤ 2*(M+1)) : x < sampleBound p n := by
    change x < 2*Nat.pair (M+1) (M+1)+2*(M+1)+2
    omega
  by_cases empty : n = []
  · refine ⟨base (M+1),small le_rfl,fun x hx => ?_,by simp [empty]⟩
    rw [base_eq]
    intro e
    have big := Nat.left_le_pair (base (M+1)) 0
    have le := pn hx
    change x = marker (base (M+1)) at e
    dsimp [base,marker] at e big
    omega
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ empty
  cases aa : active hit i with
  | false =>
    have eq : y = marker i := by
      by_contra ne
      exact drop y hy ⟨by simpa [owner,aa] using ne,by simp [extra,aa]⟩
    have bound := Nat.left_le_pair i 0
    change i ≤ marker i at bound
    refine ⟨i,small ?_,keep,drop⟩
    have le := nn hy
    omega
  | true =>
    have co : owner hit i = base (source i) := by simp [owner,aa]
    by_cases only : ∀ x ∈ n, x = marker (owner hit i)
    · refine ⟨base (source i),small ?_,fun x hx => ?_,fun x hx => ?_⟩
      · have le := nn hy
        have eq := only y hy
        have bb := Nat.left_le_pair (owner hit i) 0
        change owner hit i ≤ marker (owner hit i) at bb
        omega
      · rw [base_eq]
        exact co ▸ (keep x hx).1
      · rw [base_eq]
        exact fun h => h (co ▸ only x hx)
    · push Not at only
      obtain ⟨x,hx,ne⟩ := only
      have he : x ∈ extra hit q i := by
        by_contra no
        exact drop x hx ⟨ne,no⟩
      simp only [extra,aa,ite_true] at he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
      have ex := nn hx
      have el := Nat.left_le_pair (owner hit i) (Nat.pair (stage i) a + 1)
      have er := Nat.right_le_pair (owner hit i) (Nat.pair (stage i) a + 1)
      have tl := Nat.left_le_pair (stage i) a
      unfold entry at ex
      unfold base at co
      have e_bound : source i < M+1 := by omega
      have t_bound : stage i < M+1 := by omega
      have pair_bound := (Nat.pair_lt_pair_left _ e_bound).trans (Nat.pair_lt_pair_right _ t_bound)
      have form := active_id aa
      unfold trial at form
      refine ⟨i,?_,keep,drop⟩
      change i < 2*Nat.pair (M+1) (M+1)+2*(M+1)+2
      omega

end RobustTelltales.Columns
