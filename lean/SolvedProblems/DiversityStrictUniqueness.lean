module

public import SolvedProblems.DiversityThresholdIntegral

@[expose] public section
noncomputable section
namespace PairConflictDiversity.Dissimilarity
open Set Finset
variable {I J : Type*} [Fintype I] [Fintype J]

theorem extra_type (D : Dissimilarity J) (f : I ↪ J) (i₀ : I) (z : J) (sep : ∀ i,0<D.dist z (f i)) :
    (D.pullback f).fineScore < D.fineScore := by
  classical
  let A := D.pullback f
  let embed (k : A.Types) := D.code (mapPair f (A.rep k))
  have inj : Function.Injective embed := by
    intro j k eq
    have zero := (D.zero_iff_code ..).2 eq
    have eq' : A.code (A.rep j)=A.code (A.rep k) := (A.zero_iff_code ..).1 zero
    simpa only [A.code_rep] using eq'
  have w (j) : A.classWeight j = D.classWeight (embed j) := D.weight_code (mapPair f (A.rep j))
  let old := Finset.univ.image embed
  let new := D.code (z,f i₀)
  have newpos : 0<D.classWeight new := by
    change 0<D.classWeight (D.code _)
    rw [←D.weight_code]; exact sep _
  have fresh : new∉old := by
    intro mem
    obtain ⟨j,_,eq⟩ := mem_image.mp mem
    have hzero := (D.zero_iff_code ..).2 eq.symm
    have hpos : 0<D.bottleneck (z,f i₀) (mapPair f (A.rep j)) := by
      unfold bottleneck
      exact lt_min ((sep _).trans_le (le_max_left ..)) ((sep _).trans_le (le_max_left ..))
    exact hpos.ne' hzero
  have oldsum : A.fineScore = ∑ j ∈ old,D.classWeight j := by
    unfold fineScore old
    rw [sum_image inj.injOn]; exact sum_congr rfl (fun j _ => w j)
  calc A.fineScore < ∑ j ∈ insert new old,D.classWeight j := by rw [oldsum,sum_insert fresh]; linarith
       _ ≤ D.fineScore := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => D.nn ..)

theorem gain_from_new (D : Dissimilarity J) (f : I ↪ J) (i₀ : I) (z : J) (sep : ∀ i,0<D.dist z (f i)) :
    (D.pullback f).diversity < D.diversity :=
  strict_of_fine (fun t _ => D.pullback_le f t) (D.extra_type f i₀ z sep)

theorem ext_dist {A B : Dissimilarity I} (h : ∀ i j,A.dist i j=B.dist i j) : A=B := by
  cases A; cases B
  congr
  funext i j; exact h i j

/-- Replacing one copy of any duplicated object by a type having positive distance from
every remaining object strictly increases the diversity, with arbitrary other duplicates. -/
theorem replace_duplicate (A B : Dissimilarity (Option I)) (i₀ : I)
    (clone : B.dist none (some i₀)=0) (old : ∀ i j,A.dist (some i) (some j)=B.dist (some i) (some j))
    (distinct : ∀ i,0<A.dist none (some i)) : B.diversity<A.diversity := by
  let incl : I ↪ Option I := ⟨some,fun _ _ => Option.some.inj⟩
  let w : Option I → I := Option.elim' i₀ id
  have sur : Function.Surjective w := fun i => ⟨some i,rfl⟩
  have zeroRow := B.clone _ _ clone
  have fold : B=(B.pullback incl).pullback w := by
    apply ext_dist
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact (B.diag _).trans (B.diag _).symm
      | some j => exact congrFun zeroRow (some j)
    | some i =>
      cases j with
      | none => exact (B.symm _ _).trans ((congrFun zeroRow (some i)).trans (B.symm _ _))
      | some j => rfl
  have same : A.pullback incl=B.pullback incl := ext_dist old
  calc B.diversity = ((B.pullback incl).pullback w).diversity := congrArg diversity fold
       _ = (B.pullback incl).diversity := clone_invariance _ w sur
       _ = (A.pullback incl).diversity := congrArg diversity same.symm
       _ < A.diversity := A.gain_from_new incl i₀ none distinct

end PairConflictDiversity.Dissimilarity
