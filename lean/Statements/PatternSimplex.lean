module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

section

namespace PatternGrid

open Polynomial Matrix Finset
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Integer interpolation still works after quotienting the complex coordinate ring
by an arbitrary (possibly nonprime) ideal: differences of distinct integers are units. -/
theorem grid_roots (r : ℕ) (P : R[X]) (deg : P.natDegree ≤ r)
    (roots : ∀ j : Fin (r+1), P.eval ((j:ℕ):R) = 0) : P = 0 := by
  nontriviality R
  induction r generalizing P with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)]
    have z := roots 0
    simpa [coeff_zero_eq_eval_zero] using z
  | succ r ih =>
    obtain ⟨Q,eq⟩ := Polynomial.dvd_iff_isRoot.mpr (roots (Fin.last (r+1)))
    by_cases z : Q = 0
    · simp [eq,z]
    suffices Q = 0 by simp [eq,this]
    apply ih
    · rw [eq, (monic_X_sub_C _).natDegree_mul' z,natDegree_X_sub_C] at deg
      omega
    · intro j
      have hj := roots j.castSucc
      rw [eq] at hj
      simp only [eval_mul,eval_sub,eval_X,eval_C,Fin.val_castSucc,Fin.val_last] at hj
      have ne : ((j:ℕ):ℚ) - ((r+1:ℕ):ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast j.isLt.ne)
      have un := (isUnit_iff_ne_zero.mpr ne).map (algebraMap ℚ R)
      have q : IsUnit (((j:ℕ):R)-((r+1:ℕ):R)) := by simpa using un
      exact q.mul_right_eq_zero.mp hj

abbrev Square (r : ℕ) (T : Type*) := Matrix (Fin r) (Fin r) T

theorem pencil (r : ℕ) (A B : Square r R)
    (zero : ∀ j : Fin (r+1), ((((j:ℕ):R) • A) + B).det = 0) (x : R) :
    (x • A + B).det = 0 := by
  let M : Square r R[X] := (X : R[X]) • A.map C + B.map C
  have ev (t : R) : M.det.eval t = (t • A + B).det := by
    change (evalRingHom t) M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M,Matrix.map_apply,smul_eq_mul]; ring
  have h := grid_roots r M.det (by simpa [M] using natDegree_det_X_add_C_le A B)
    (fun j => (ev _).trans (zero j))
  rw [← ev,h,eval_zero]

def mix {E : Type*} [AddCommMonoid E] [Module ℚ E] {e : ℕ}
    (U : Fin e → E) (t : Fin e → ℚ) : E := ∑ i, t i • U i

theorem mix_succ {E : Type*} [AddCommMonoid E] [Module ℚ E] {e : ℕ}
    (U : Fin (e+1) → E) (t : Fin (e+1) → ℚ) :
    mix U t = t 0 • U 0 + mix (U ∘ Fin.succ) (t ∘ Fin.succ) :=
  Fin.sum_univ_succ _

/-- The determinant vanishes on the entire rational coefficient space once it
vanishes on the finite tensor grid. No reducedness of R is required. -/
theorem grid (r e : ℕ) (U : Fin e → Square r R) (B : Square r R)
    (test : ∀ t : Fin e → Fin (r+1), (mix U (fun i => ((t i:ℕ):ℚ)) + B).det = 0)
    (x : Fin e → ℚ) : (mix U x + B).det = 0 := by
  induction e generalizing B with
  | zero => simpa [mix] using test (fun i => Fin.elim0 i)
  | succ e ih =>
    let V := U ∘ Fin.succ
    let D := mix V (x ∘ Fin.succ) + B
    have h (j : Fin (r+1)) : ((((j:ℕ):R) • U 0) + D).det = 0 := by
      have small (t : Fin e → Fin (r+1)) :
          (mix V (fun i => ((t i:ℕ):ℚ)) + (((j:ℕ):ℚ) • U 0 + B)).det = 0 := by
        have g := test (Fin.cons j t)
        rw [mix_succ] at g
        simpa [V,Function.comp_def,add_left_comm,add_comm,add_assoc] using g
      have g := ih V (((j:ℕ):ℚ) • U 0 + B) small (x ∘ Fin.succ)
      convert g using 2
      ext i l
      simp [D,Algebra.smul_def,Matrix.smul_apply,add_left_comm,add_comm,add_assoc]
    have g := pencil r (U 0) D h (algebraMap ℚ R (x 0))
    rw [mix_succ]
    simpa [D,V,IsScalarTower.algebraMap_smul,add_assoc] using g

theorem grid_mem (I : Ideal R) (r e : ℕ) (U : Fin e → Square r R)
    (test : ∀ t : Fin e → Fin (r+1), (mix U (fun i => ((t i:ℕ):ℚ))).det ∈ I)
    (x : Fin e → ℚ) : (mix U x).det ∈ I := by
  let g := Ideal.Quotient.mkₐ ℚ I
  let V : Fin e → Square r (R ⧸ I) := fun i => (U i).map g
  have val (t : Fin e → ℚ) : g (mix U t).det = (mix V t).det := by
    rw [AlgHom.map_det]; congr 1
    ext i j
    simp [mix,V,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change g (mix U x).det = 0
  rw [val]
  simpa using grid r e V 0 (fun t => by
    rw [add_zero,← val]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (test t)) x

end
end PatternGrid

end

section

namespace PatternGrid
noncomputable section
open Finset Matrix

abbrev ZVec (k : ℕ) := Fin k → ℤ
def ratVec {k : ℕ} (z : ZVec k) (j : Fin k) : ℚ := z j

def support {h k : ℕ} (A : Matrix (Fin h) (Fin k) ℤ) (z : ZVec k) : Finset (Fin h) :=
  univ.filter fun i => A.mulVecLin z i ≠ 0

def directions {h k} (A : Matrix (Fin h) (Fin k) ℤ) (S : Finset (Fin h)) :
    Submodule ℤ (ZVec k) where
  carrier := {z | ∀ i ∉ S, A.mulVecLin z i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add,Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [map_smul,Pi.smul_apply,hx i hi,smul_zero]

theorem mem_directions {h k A S} {z : ZVec k} :
    z ∈ directions (h:=h) A S ↔ support A z ⊆ S := by
  change (∀ i ∉ S, A.mulVecLin z i = 0) ↔ _
  simp only [support,subset_iff,mem_filter,mem_univ,true_and]
  constructor
  · intro hz i hi; by_contra hn; exact hi (hz i hn)
  · intro hz i hi; by_contra hn; exact hi (hz hn)

/-- The columns can be any integer basis of the rational nullspace of rows outside S;
we only require them to span the rational images of its integer points. -/
structure Chart {h k} (A : Matrix (Fin h) (Fin k) ℤ) (S : Finset (Fin h)) where
  e : ℕ
  U : Fin e → ZVec k
  inside : ∀ j, U j ∈ directions A S
  spans : ∀ z ∈ directions A S, ∃ t : Fin e → ℚ, mix (fun j => ratVec (U j)) t = ratVec z

theorem chart_exists {h k} (A : Matrix (Fin h) (Fin k) ℤ) (S : Finset (Fin h)) :
    Nonempty (Chart A S) := by
  let V := ratVec '' (directions A S : Set (ZVec k))
  obtain ⟨v,hv,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ V
  choose u hu heq using hv
  refine ⟨⟨_,u,hu,?_⟩⟩
  intro z hz
  have mem : ratVec z ∈ Submodule.span ℚ (Set.range v) := by
    rw [hspan]; exact Submodule.subset_span ⟨z,hz,rfl⟩
  obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  exact ⟨t,by simpa only [mix,heq] using ht⟩

def zMix {k e} (U : Fin e → ZVec k) (t : Fin e → ℕ) : ZVec k :=
  ∑ i, ((t i):ℤ) • U i

theorem ratVec_mix {k e} (U : Fin e → ZVec k) (t : Fin e → ℕ) :
    ratVec (zMix U t) = mix (fun j => ratVec (U j)) (fun j => (t j:ℚ)) := by
  ext i
  simp [ratVec,zMix,mix,Finset.sum_apply,Pi.smul_apply]

def index {h k} {A : Matrix (Fin h) (Fin k) ℤ} (C : ∀ S, Chart A S) :=
  (S : Finset (Fin h)) × (Fin (C S).e → Fin (S.card+2))

def point {h k A} (C : ∀ S, Chart (h:=h) (k:=k) A S) (v : index C) :=
  zMix (C v.1).U (fun j => (v.2 j:ℕ))

theorem finite_points {h k A} (C : ∀ S, Chart (h:=h) (k:=k) A S) :
    (Set.range (point C)).Finite := by
  unfold index at *
  exact Set.finite_range _

variable {R : Type*} [CommRing R] [Algebra ℚ R]
def minors {h k q d} (A : Matrix (Fin h) (Fin k) ℤ) (M : Fin k → Matrix (Fin q) (Fin d) R)
    (D : Set (ZVec k)) : Set R :=
  {a | ∃ z ∈ D, ∃ rows : Fin ((support A z).card+1) → Fin q,
    ∃ cols : Fin ((support A z).card+1) → Fin d, ((mix M (ratVec z)).submatrix rows cols).det = a}

/-- A larger minor belongs to the ideal generated by any fixed smaller size of minors. -/
theorem enlarge {q d} (I : Ideal R) (M : Matrix (Fin q) (Fin d) R) (s r : ℕ) (le : s≤r)
    (base : ∀ (u : Fin s → Fin q) (v : Fin s → Fin d), (M.submatrix u v).det ∈ I)
    (u : Fin r → Fin q) (v : Fin r → Fin d) : (M.submatrix u v).det ∈ I := by
  induction r,le using Nat.le_induction with
  | base => exact base u v
  | succ r hr ih =>
    rw [Matrix.det_succ_row_zero]; apply I.sum_mem
    intro j _
    apply I.mul_mem_left
    simpa only [Matrix.submatrix_submatrix] using ih (u ∘ Fin.succ) (v ∘ j.succAbove)

theorem mapped_mix {k e q d r} (M : Fin k → Matrix (Fin q) (Fin d) R)
    (U : Fin e → ZVec k) (t : Fin e → ℚ) (rows : Fin r → Fin q) (cols : Fin r → Fin d) :
    mix (fun i => (mix M (ratVec (U i))).submatrix rows cols) t =
      (mix M (mix (fun i => ratVec (U i)) t)).submatrix rows cols := by
  ext a b
  simp only [mix,Matrix.sum_apply,Matrix.smul_apply,Matrix.submatrix_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

/-- The ordinary smallest forbidden minors on a finite integer list generate the
same ideal as the ordinary constraints at every integer combination. -/
theorem finite_rank_generators {h k q d} (A : Matrix (Fin h) (Fin k) ℤ)
    (M : Fin k → Matrix (Fin q) (Fin d) R) (C : ∀ S, Chart A S) :
    Ideal.span (minors A M (Set.range (point C))) = Ideal.span (minors A M Set.univ) := by
  apply le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
  · rintro a ⟨z,_,u,v,rfl⟩
    exact ⟨z,Set.mem_univ _,u,v,rfl⟩
  · rintro a ⟨z,_,u,v,rfl⟩
    let S := support A z
    let I := Ideal.span (minors A M (Set.range (point C)))
    change ((mix M (ratVec z)).submatrix u v).det ∈ I
    obtain ⟨t,ht⟩ := (C S).spans z (mem_directions.mpr (by exact Finset.Subset.rfl))
    let B (j : Fin (C S).e) := ((mix M (ratVec ((C S).U j))).submatrix u v)
    have test (f : Fin (C S).e → Fin (S.card+2)) :
        (mix B (fun j => ((f j:ℕ):ℚ))).det ∈ I := by
      let w := point C ⟨S,f⟩
      have hw : w ∈ directions A S := by
        change (∑ i, ((f i : ℕ) : ℤ) • (C S).U i) ∈ directions A S
        exact (directions A S).sum_mem fun i _ => (directions A S).smul_mem _ ((C S).inside i)
      have smaller := Finset.card_le_card (mem_directions.mp hw)
      have mem (a : Fin ((support A w).card+1) → Fin q) (b : Fin ((support A w).card+1) → Fin d) : ((mix M (ratVec w)).submatrix a b).det ∈ I := by
        apply Ideal.subset_span
        exact ⟨w,⟨⟨S,f⟩,rfl⟩,a,b,rfl⟩
      change (mix (fun j => (mix M (ratVec ((C S).U j))).submatrix u v) _).det ∈ I
      rw [mapped_mix,← ratVec_mix]
      exact enlarge I _ ((support A w).card+1) (S.card+1) (by omega) mem u v
    have ans := grid_mem I (S.card+1) (C S).e B test t
    simpa only [B,mapped_mix,ht] using ans

theorem finite_answer {h k q d} (A : Matrix (Fin h) (Fin k) ℤ)
    (M : Fin k → Matrix (Fin q) (Fin d) R) :
    ∃ V : Finset (ZVec k), Ideal.span (minors A M V) = Ideal.span (minors A M Set.univ) := by
  classical
  let C := fun S => (chart_exists A S).some
  exact ⟨(finite_points C).toFinset,by simpa using finite_rank_generators A M C⟩

end
end PatternGrid

end

section

namespace PatternGrid
noncomputable section
open Finset Matrix

variable {R : Type*} [CommRing R]
/-- Multilinearity and inclusion-exclusion express the determinant of a sum in the
additive subgroup generated by determinants of sums with at most r summands. -/
theorem small_sums {ι : Type*} [Fintype ι] (I : Ideal R) (r : ℕ) (U : ι → Square r R)
    (hs : ∀ s : Finset ι, s.card ≤ r → (∑ i ∈ s, U i).det ∈ I) : (∑ i, U i).det ∈ I := by
  classical
  let used (f : Fin r → ι) := univ.image f
  let term (f : Fin r → ι) := (Matrix.of fun i j => U (f i) i j).det
  let part (t : Finset ι) := ∑ f ∈ univ.filter (fun f => used f = t), term f
  have expand (s : Finset ι) : (∑ t ∈ s.powerset, part t) = (∑ i ∈ s, U i).det := by
    unfold part
    rw [Finset.sum_fiberwise_eq_sum_filter]
    have terms := Matrix.detRowAlternating.toMultilinearMap.map_sum_finset
      (fun (i : Fin r) (j : ι) => U j i) (fun _ => s)
    rw [show (∑ a ∈ s, U a) = Matrix.of (fun i j => ∑ a ∈ s, U a i j) by
      ext i j; simp [Matrix.sum_apply]]
    have lhs : (Matrix.of fun i j => ∑ a ∈ s, U a i j).det =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin r => s), term f := by
      convert terms using 1
      · congr 1
        ext i j; simp [Matrix.of_apply,Finset.sum_apply]
      · rfl
    rw [lhs]
    congr 1; ext f
    simp [used,Finset.image_subset_iff]
  have belongs (n : ℕ) (s : Finset ι) (hn : s.card = n) : part s ∈ I := by
    induction n using Nat.strong_induction_on generalizing s with
    | h n ih =>
      by_cases small : n ≤ r
      · have inside : s ∈ s.powerset := mem_powerset.mpr Subset.rfl
        have lower : (∑ t ∈ s.powerset.erase s, part t) ∈ I := by
          apply I.sum_mem
          intro t ht
          obtain ⟨ne,inc⟩ := mem_erase.mp ht
          exact ih t.card (hn ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp inc,ne⟩)) t rfl
        have sum := I.sub_mem (hs s (hn ▸ small)) lower
        rw [← expand,← sum_erase_add _ _ inside] at sum
        simpa using sum
      · have empty : (univ.filter fun f => used f = s) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro f hf
          have e := (mem_filter.mp hf).2
          have bd : (used f).card ≤ r := by simpa [used] using (card_image_le (f:=f) (s:=univ))
          rw [e,hn] at bd; omega
        simp [part,empty]
  rw [← expand]
  exact I.sum_mem fun t _ => belongs _ t rfl

variable [Algebra ℚ R]

abbrev Small (e r : ℕ) := {t : Fin e → Fin (r+1) // ∑ j, (t j:ℕ) ≤ r}
def simplexIndex {h k A} (C : ∀ S, Chart (h:=h) (k:=k) A S) :=
  (S : Finset (Fin h)) × Small (C S).e (S.card+1)
def simplexPoint {h k A} (C : ∀ S, Chart (h:=h) (k:=k) A S) (v : simplexIndex C) :=
  zMix (C v.1).U (fun j => (v.2.val j:ℕ))

/-- The simplex of total coordinate sum at most r suffices in the block determinant test. -/
theorem simplex_mem (I : Ideal R) (r e : ℕ) (U : Fin e → Square r R)
    (test : ∀ t : Small e r, (mix U (fun j => ((t.val j:ℕ):ℚ))).det ∈ I)
    (x : Fin e → ℚ) : (mix U x).det ∈ I := by
  classical
  apply grid_mem I r e U _ x
  intro b
  let T := (j : Fin e) × Fin ((b j):ℕ)
  let count (s : Finset T) (j : Fin e) := (s.filter (fun a => a.1=j)).card
  have countSum (s : Finset T) : ∑ j, count s j = s.card := by
    exact (card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=fun v : T => v.1) (fun _ _ => mem_univ _)).symm
  have partition (s : Finset T) : (∑ a ∈ s, U a.1) = mix U (fun j => (count s j:ℚ)) := by
    unfold mix
    rw [← sum_fiberwise_of_maps_to (s:=s) (t:=univ) (g:=fun v : T => v.1) (fun _ _ => mem_univ _) (fun a : T => U a.1)]
    apply sum_congr rfl
    intro j _
    rw [show (∑ a ∈ s.filter (fun a => a.1=j), U a.1) =
        ∑ a ∈ s.filter (fun a => a.1=j), U j by
      apply sum_congr rfl; intro a ha; rw [(mem_filter.mp ha).2]]
    simp only [sum_const,Nat.cast_smul_eq_nsmul,count]
  have sm (s : Finset T) (h : s.card ≤ r) : (∑ a ∈ s, U a.1).det ∈ I := by
    let t : Fin e → Fin (r+1) := fun j => ⟨count s j,by
      have v := single_le_sum (s:=univ) (f:=count s) (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [countSum] at v; omega⟩
    rw [partition]
    exact test ⟨t,(countSum s).le.trans h⟩
  have all := small_sums I r (fun a : T => U a.1) sm
  simpa only [T,Fintype.sum_sigma,mix,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul] using all

/-- The manuscript's sampling list: for each smaller feasible support, take precisely
the nonnegative integer coefficients on the simplex of degree card(S)+1. -/
def samples {h k A} (C : ∀ S, Chart (h:=h) (k:=k) A S) (m : ℕ) : Set (ZVec k) :=
  {z | ∃ v : simplexIndex C, v.1.card < m ∧ simplexPoint C v = z}

theorem samples_finite {h k A} (C : ∀ S, Chart (h:=h) (k:=k) A S) (m : ℕ) :
    (samples C m).Finite := by
  letI : Finite (simplexIndex C) := by unfold simplexIndex; infer_instance
  have fr : (Set.range (simplexPoint C)).Finite := Set.finite_range _
  apply fr.subset
  rintro z ⟨v,_,rfl⟩; exact ⟨v,rfl⟩

theorem oversize {q d r} (M : Matrix (Fin q) (Fin d) R) (big : min q d < r)
    (u : Fin r → Fin q) (v : Fin r → Fin d) : (M.submatrix u v).det = 0 := by
  rcases min_lt_iff.mp big with h|h
  · have ninj : ¬Function.Injective u := fun inj => by
      have e := Fintype.card_le_of_injective u inj; simp at e; omega
    obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp ninj
    exact Matrix.det_zero_of_row_eq ne (by ext t; simp [Matrix.submatrix_apply,e])
  · have ninj : ¬Function.Injective v := fun inj => by
      have e := Fintype.card_le_of_injective v inj; simp at e; omega
    obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp ninj
    exact Matrix.det_zero_of_column_eq ne (by intro t; simp [Matrix.submatrix_apply,e])

/-- Exact ideal equality at the source's integer sampling budget, uniformly in the
block matrices. Applying it to matrices of independent indeterminates gives the
pattern rank ideal over the complex coordinate ring. -/
theorem simplex_generators {h k q d} (A : Matrix (Fin h) (Fin k) ℤ)
    (M : Fin k → Matrix (Fin q) (Fin d) R) (C : ∀ S, Chart A S) :
    Ideal.span (minors A M (samples C (min q d))) = Ideal.span (minors A M Set.univ) := by
  apply le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
  · rintro a ⟨z,_,u,v,rfl⟩
    exact ⟨z,Set.mem_univ _,u,v,rfl⟩
  · rintro a ⟨z,_,u,v,rfl⟩
    let S := support A z
    let I := Ideal.span (minors A M (samples C (min q d)))
    change ((mix M (ratVec z)).submatrix u v).det ∈ I
    by_cases hs : S.card < min q d
    · obtain ⟨t,ht⟩ := (C S).spans z (mem_directions.mpr (by exact Finset.Subset.rfl))
      let B (j : Fin (C S).e) := ((mix M (ratVec ((C S).U j))).submatrix u v)
      have test (f : Small (C S).e (S.card+1)) :
          (mix B (fun j => ((f.val j:ℕ):ℚ))).det ∈ I := by
        let w := simplexPoint C ⟨S,f⟩
        have hw : w ∈ directions A S := by
          change (∑ i, ((f.val i : ℕ) : ℤ) • (C S).U i) ∈ directions A S
          exact (directions A S).sum_mem fun i _ => (directions A S).smul_mem _ ((C S).inside i)
        have smaller := Finset.card_le_card (mem_directions.mp hw)
        have mem (a : Fin ((support A w).card+1) → Fin q) (b : Fin ((support A w).card+1) → Fin d) :
            ((mix M (ratVec w)).submatrix a b).det ∈ I := by
          apply Ideal.subset_span
          exact ⟨w,⟨⟨S,f⟩,hs,rfl⟩,a,b,rfl⟩
        change (mix (fun j => (mix M (ratVec ((C S).U j))).submatrix u v) _).det ∈ I
        rw [mapped_mix,← ratVec_mix]
        exact enlarge I _ ((support A w).card+1) (S.card+1) (by omega) mem u v
      have ans := simplex_mem I (S.card+1) (C S).e B test t
      simpa only [B,mapped_mix,ht] using ans
    · rw [oversize _ (show min q d < (support A z).card+1 by change min q d < S.card+1; omega)]
      exact I.zero_mem

end
end PatternGrid

end
