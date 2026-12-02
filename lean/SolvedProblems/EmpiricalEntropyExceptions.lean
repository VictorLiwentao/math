module

public import SolvedProblems.EmpiricalEntropyTuples
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Finset

noncomputable def bad (I N k : ℕ) : Finset (Fin I → ℕ) := by
  classical
  exact (ordered I N).filter (fun t => ¬Good k t)

def multiples (N q : ℕ) := (Finset.Ioc 0 N).filter fun t => q∣t

theorem multiples_card (N q : ℕ) : (multiples N q).card=N/q := Nat.Ioc_filter_dvd_card_eq_div ..

theorem free_coordinate {I : ℕ} (many : 3≤I) (i j : Fin I) :
    ∃ ℓ : Fin I, i≠ℓ ∧ j≠ℓ := by
  have sz := Finset.card_pair_eq_one_or_two (a:=i) (b:=j)
  obtain ⟨ℓ,_,h⟩ := exists_mem_notMem_of_card_lt_card (s:={i,j}) (t:=univ)
    (by rw [card_univ,Fintype.card_fin]; omega)
  exact ⟨ℓ,fun eq => h (eq ▸ mem_insert_self _ _),fun eq => h (eq ▸ mem_insert_of_mem (mem_singleton_self _))⟩

noncomputable def smoothEvent (I N k : ℕ) (i : Fin I) :=
  (ordered I N).filter fun t => t i∈N.smoothNumbersUpTo k

noncomputable def squareEvent (I N : ℕ) (i : Fin I) (q : ℕ) :=
  (ordered I N).filter fun t => t i∈multiples N (q^2)

noncomputable def sharedEvent (I N : ℕ) (ij : Fin I × Fin I) (q : ℕ) :=
  if ij.1=ij.2 then ∅ else
    (ordered I N).filter fun t => t ij.1∈multiples N q ∧ t ij.2∈multiples N q

theorem bad_cover (I N k : ℕ) :
    bad I N k ⊆ (univ.biUnion (smoothEvent I N k)) ∪
      ((univ : Finset (Fin I)).biUnion fun i => (Icc k N).biUnion (squareEvent I N i)) ∪
      ((univ : Finset (Fin I × Fin I)).biUnion fun ij => (Icc k N).biUnion (sharedEvent I N ij)) := by
  classical
  intro t ht
  obtain ⟨ord,no⟩ := mem_filter.mp ht
  have pos := ((mem_ordered t).1 ord).2
  by_contra out
  apply no
  constructor
  · intro i
    by_contra! all
    have smooth : t i∈Nat.smoothNumbers k := Nat.mem_smoothNumbers'.2 (fun p pp d => by
      by_contra! ge; exact all p ge pp d)
    apply out
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨ord,Nat.mem_smoothNumbersUpTo.mpr ⟨part_le ord i,smooth⟩⟩⟩))
  · intro i p kp pp div
    have le := Nat.le_of_dvd (pos i) ((dvd_pow_self p (by decide : 2≠0)).trans div)
    apply out
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨p,mem_Icc.mpr ⟨kp,le.trans (part_le ord i)⟩,mem_filter.mpr
        ⟨ord,mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos i,part_le ord i⟩,div⟩⟩⟩⟩))
  · intro i j ne p kp pp di dj
    have le := Nat.le_of_dvd (pos i) di
    apply out
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_univ _,mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨kp,le.trans (part_le ord i)⟩,?_⟩⟩
    simp only [sharedEvent,ne,ite_false]
    exact mem_filter.mpr ⟨ord,mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos i,part_le ord i⟩,di⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos j,part_le ord j⟩,dj⟩⟩

theorem inverse_square_tail (k N : ℕ) (pk : 2≤k) :
    ∑ q ∈ Icc k N, 1/(q:ℝ)^2 ≤ 1/((k:ℝ)-1) := by
  have tel (m : ℕ) (km : k≤m+1) :
      ∑ q ∈ Icc k m, 1/(q:ℝ)^2 ≤ 1/((k:ℝ)-1)-1/(m:ℝ) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases eq : k=m+2
      · rw [Icc_eq_empty_of_lt (by omega),sum_empty,eq]
        push_cast; ring_nf; simp
      · have km' : k≤m+1 := by omega
        have m0 : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
        have m1 : (0:ℝ)<m+1 := by positivity
        rw [←Finset.insert_Icc_right_eq_Icc_add_one km',Finset.sum_insert (by simp)]
        push_cast
        have diff : 1/(m:ℝ)^1 - 1/((m:ℝ)+1) ≥ 1/((m:ℝ)+1)^2 := by
          simp only [pow_one]
          field_simp
          nlinarith
        simp only [pow_one] at diff
        linarith [ih km']
  by_cases kn : k≤N+1
  · have := tel N kn
    linarith [show 0≤1/(N:ℝ) by positivity]
  · rw [Icc_eq_empty_of_lt (by omega : N<k),Finset.sum_empty]
    have : 0<(k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<k by omega))
    positivity

theorem sum_card_biunion {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β) :
    ((s.biUnion f).card:ℝ) ≤ ∑ i∈s, ((f i).card:ℝ) := by
  exact_mod_cast (Finset.card_biUnion_le (s:=s) (t:=f))

theorem exceptions_bound (r N k : ℕ) (pk : 2≤k) :
    let I := r+3
    ((bad I N k).card:ℝ) ≤
      I*(N.smoothNumbersUpTo k).card*(N:ℝ)^(r+1) +
      ((I:ℝ)+(I:ℝ)^2)*(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) := by
  classical
  let I := r+3
  let P := Finset.Icc k N
  let A := univ.biUnion (smoothEvent I N k)
  let B := (univ : Finset (Fin I)).biUnion (fun i => P.biUnion (squareEvent I N i))
  let C := (univ : Finset (Fin I × Fin I)).biUnion (fun ij => P.biUnion (sharedEvent I N ij))
  have card : (bad I N k).card≤A.card+B.card+C.card :=
    (card_le_card (bad_cover I N k)).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le A B) _))
  have pc := inverse_square_tail k N pk
  have eqI : I-2=r+1 := by dsimp [I]; omega
  have eqJ : I-3=r := by dsimp [I]; omega
  have small : (A.card:ℝ)≤(I:ℝ)*(N.smoothNumbersUpTo k).card*(N:ℝ)^(r+1) := calc
    _ ≤ ∑ i : Fin I, ((smoothEvent I N k i).card:ℝ) := sum_card_biunion _ _
    _ ≤ ∑ _i : Fin I, ((N.smoothNumbersUpTo k).card:ℝ)*(N:ℝ)^(r+1) := by
      apply sum_le_sum
      intro i _
      obtain ⟨l,ne,_⟩ := free_coordinate (by dsimp [I]; omega) i i
      exact_mod_cast (by simpa [eqI,smoothEvent] using count_one (N:=N) l i ne (N.smoothNumbersUpTo k))
    _ = _ := by simp [mul_assoc]
  have divb (q : ℕ) (hq : 0<q) : ((N/q:ℕ):ℝ)≤(N:ℝ)/q := by
    rw [le_div_iff₀ (by exact_mod_cast hq)]
    exact_mod_cast Nat.div_mul_le_self N q
  have sq (i : Fin I) :
      ((P.biUnion (squareEvent I N i)).card:ℝ)≤(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) := calc
    _ ≤ ∑ q ∈ P, ((squareEvent I N i q).card:ℝ) := sum_card_biunion _ _
    _ ≤ ∑ q ∈ P,(N:ℝ)^(r+2)*(1/(q:ℝ)^2) := by
      apply sum_le_sum; intro q hq
      obtain ⟨l,ne,_⟩ := free_coordinate (by dsimp [I]; omega) i i
      have c := count_one (N:=N) l i ne (multiples N (q^2))
      rw [multiples_card,eqI] at c
      have qpos := (by omega : 0<k).trans_le (mem_Icc.mp hq).1
      have d := divb (q^2) (by positivity)
      push_cast at d
      calc
        _ ≤ ((N/q^2:ℕ):ℝ)*(N:ℝ)^(r+1) := by exact_mod_cast c
        _ ≤ (N:ℝ)/(q:ℝ)^2*(N:ℝ)^(r+1) := mul_le_mul_of_nonneg_right d (by positivity)
        _ = _ := by rw [pow_succ (N:ℝ) (r+1)]; ring
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left pc (by positivity)
  have dup (ij : Fin I × Fin I) :
      ((P.biUnion (sharedEvent I N ij)).card:ℝ)≤(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) := calc
    _ ≤ ∑ q ∈ P, ((sharedEvent I N ij q).card:ℝ) := sum_card_biunion _ _
    _ ≤ ∑ q ∈ P,(N:ℝ)^(r+2)*(1/(q:ℝ)^2) := by
      apply sum_le_sum; intro q hq
      by_cases eq : ij.1=ij.2
      · simp [sharedEvent,eq]; positivity
      · obtain ⟨l,ne,ne'⟩ := free_coordinate (by dsimp [I]; omega) ij.1 ij.2
        have c := count_two (N:=N) l ij.1 ij.2 ne ne' (Ne.symm eq) (multiples N q) (multiples N q)
        rw [multiples_card,eqJ] at c
        have qp := (by omega : 0<k).trans_le (mem_Icc.mp hq).1
        have d := divb q qp
        calc
          _ ≤ ((N/q:ℕ):ℝ)^2 * (N:ℝ)^r := by
            exact_mod_cast (by simpa [sharedEvent,eq,pow_two] using c)
          _ ≤ ((N:ℝ)/q)^2*(N:ℝ)^r := by gcongr
          _ = _ := by rw [pow_add]; ring
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left pc (by positivity)
  have Bcard := (sum_card_biunion univ _).trans (sum_le_sum (fun i _ => sq i))
  have Ccard := (sum_card_biunion univ _).trans (sum_le_sum (fun ij _ => dup ij))
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at Bcard Ccard
  change (_:ℝ)≤_
  have cardR : ((bad I N k).card:ℝ)≤(A.card:ℝ)+B.card+C.card := by exact_mod_cast card
  nlinarith

end EmpiricalEntropy
