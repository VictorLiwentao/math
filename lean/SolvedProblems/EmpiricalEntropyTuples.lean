module

public import SolvedProblems.EmpiricalEntropyRecovery
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Finset

def ordered (I N : ℕ) : Finset (Fin I → ℕ) :=
  (Finset.finAntidiagonal I N).filter fun t => ∀ i, 0<t i

theorem mem_ordered {I N : ℕ} (t : Fin I → ℕ) :
    t∈ordered I N ↔ (∑ i,t i)=N ∧ ∀ i,0<t i := by simp [ordered]

theorem part_le {I N : ℕ} {t : Fin I → ℕ} (h : t∈ordered I N) (i : Fin I) : t i≤N :=
  (Finset.single_le_sum (fun j _ => Nat.zero_le (t j)) (mem_univ i)).trans_eq ((mem_ordered t).1 h).1

theorem ordered_count {I N : ℕ} (hI : 0<I) (hN : I≤N) :
    (ordered I N).card=(N-1).choose (I-1) := by
  let F := (univ : Finset (Fin I)).finsuppAntidiag (N-I)
  let lift (t : Fin I →₀ ℕ) : Fin I → ℕ := fun i => t i+1
  have eq : F.image lift=ordered I N := by
    ext t
    rw [mem_ordered,mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have s : (∑ i,u i)=N-I := (mem_finsuppAntidiag.mp hu).1
      refine ⟨?_,fun _ => Nat.succ_pos _⟩
      simp [lift,sum_add_distrib,s]; omega
    · rintro ⟨s,pos⟩
      let u := Finsupp.equivFunOnFinite.symm (fun i => t i-1)
      have val (i : Fin I) : u i+1=t i := Nat.sub_add_cancel (pos i)
      have total : (∑ i,u i)+I=N := by simpa [sum_add_distrib] using (Finset.sum_congr rfl (fun i (_ : i∈univ) => val i)).trans s
      exact ⟨u,mem_finsuppAntidiag.mpr ⟨by change (∑ i,u i)=N-I; omega,subset_univ _⟩,funext val⟩
  have inj : Function.Injective lift := fun f g h => Finsupp.ext (fun i => Nat.succ.inj (congrFun h i))
  rw [←eq,card_image_of_injective _ inj]
  simp only [F,Finset.card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin]
  rw [show I+(N-I)-1=N-1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

def eraseCoordinate {I : ℕ} (pivot : Fin I) (f : Fin I → ℕ) (i : Fin I) :=
  if i=pivot then 0 else f i

/-- Once every other coordinate is fixed, the sum fixes the omitted pivot. -/
theorem restricted_bound {I N : ℕ} (S : Finset (Fin I → ℕ)) (sub : S⊆ordered I N)
    (pivot : Fin I) (ranges : Fin I → Finset ℕ)
    (adm : ∀ t∈S, ∀ j, j≠pivot → t j∈ranges j) :
    S.card ≤ ∏ j ∈ (univ.erase pivot), (ranges j).card := by
  let box (j : Fin I) := if j=pivot then ({0} : Finset ℕ) else ranges j
  have inj : Set.InjOn (eraseCoordinate pivot) S := by
    intro t ht u hu eq
    have away (j : Fin I) (ne : j≠pivot) : t j=u j := by simpa [eraseCoordinate,ne] using congrFun eq j
    have ts := ((mem_ordered t).1 (sub ht)).1
    have us := ((mem_ordered u).1 (sub hu)).1
    have sum := Finset.sum_congr (s₁:=univ.erase pivot) rfl (fun j h => away j (ne_of_mem_erase h))
    rw [←Finset.add_sum_erase univ t (mem_univ pivot)] at ts
    rw [←Finset.add_sum_erase univ u (mem_univ pivot)] at us
    funext i; by_cases e : i=pivot
    · subst i
      rw [sum] at ts
      exact Nat.add_right_cancel (ts.trans us.symm)
    · exact away i e
  have obs : S.card≤(Fintype.piFinset box).card := card_le_card_of_injOn (eraseCoordinate pivot)
    (fun t ht => Fintype.mem_piFinset.2 (fun j => by by_cases e : j=pivot <;> simp [box,eraseCoordinate,e,adm t ht])) inj
  rw [Fintype.card_piFinset,←Finset.mul_prod_erase univ (fun j => (box j).card) (mem_univ pivot)] at obs
  simp only [box,ite_true,card_singleton,one_mul] at obs
  refine obs.trans_eq (Finset.prod_congr rfl (fun j hj => ?_))
  simp [ne_of_mem_erase hj]

theorem count_one {I N : ℕ} (pivot i : Fin I) (ip : i≠pivot) (A : Finset ℕ) :
    ((ordered I N).filter (fun t => t i∈A)).card ≤ A.card*N^(I-2) := by
  let D (j : Fin I) := if j=i then A else Icc 1 N
  have h := restricted_bound (N:=N) ((ordered I N).filter (fun t => t i∈A)) (filter_subset ..) pivot D (by
    intro t ht j _
    by_cases e : j=i
    · simpa [D,e] using (mem_filter.mp ht).2
    · change t j ∈ (if j=i then A else Icc 1 N)
      rw [if_neg e]; exact mem_Icc.mpr ⟨((mem_ordered t).1 (mem_filter.mp ht).1).2 j,part_le (mem_filter.mp ht).1 j⟩)
  have mem : i∈univ.erase pivot := mem_erase.mpr ⟨ip,mem_univ _⟩
  rw [←Finset.mul_prod_erase _ (fun j => (D j).card) mem] at h
  have ext : (∏ j ∈ (univ.erase pivot).erase i, (D j).card)=N^(I-2) := by
    calc
      _ = ∏ _j ∈ (univ.erase pivot).erase i, N := prod_congr rfl (fun j hj => by simp [D,ne_of_mem_erase hj])
      _ = _ := by simp [card_erase_of_mem,mem,Nat.sub_sub]
  simpa [D,ext] using h

theorem count_two {I N : ℕ} (pivot i j : Fin I) (ip : i≠pivot) (jp : j≠pivot) (ji : j≠i)
    (A B : Finset ℕ) :
    ((ordered I N).filter (fun t => t i∈A ∧ t j∈B)).card ≤ A.card*B.card*N^(I-3) := by
  let D (a : Fin I) := if a=i then A else if a=j then B else Icc 1 N
  have h := restricted_bound (N:=N) ((ordered I N).filter (fun t => t i∈A ∧ t j∈B)) (filter_subset ..) pivot D (by
    intro t ht a _
    obtain ⟨ord,ai,bj⟩ := mem_filter.mp ht
    by_cases e : a=i
    · simpa [D,e] using ai
    · by_cases f : a=j
      · simpa [D,e,f,ji] using bj
      · change t a∈(if a=i then A else if a=j then B else Icc 1 N)
        rw [if_neg e,if_neg f]; exact mem_Icc.mpr ⟨((mem_ordered t).1 ord).2 a,part_le ord a⟩)
  have mi : i∈univ.erase pivot := mem_erase.mpr ⟨ip,mem_univ _⟩
  have mj : j∈(univ.erase pivot).erase i := mem_erase.mpr ⟨ji,mem_erase.mpr ⟨jp,mem_univ _⟩⟩
  rw [←Finset.mul_prod_erase _ (fun a => (D a).card) mi,←Finset.mul_prod_erase _ (fun a => (D a).card) mj] at h
  have ext : (∏ a ∈ ((univ.erase pivot).erase i).erase j, (D a).card)=N^(I-3) := by
    calc
      _ = ∏ _a ∈ ((univ.erase pivot).erase i).erase j, N := prod_congr rfl (fun a ha => by
        simp [D,ne_of_mem_erase ha,ne_of_mem_erase (mem_of_mem_erase ha)])
      _ = _ := by simp [card_erase_of_mem,mi,mj,Nat.sub_sub]
  rw [ext] at h
  simpa [D,ji,mul_assoc] using h

end EmpiricalEntropy
