module

public import SolvedProblems.DissimilarityPairs

@[expose] public section
noncomputable section
namespace PairConflictDiversity
open Finset Set
variable {I J : Type*} [Fintype I] [Fintype J]

theorem strict_fiber_sum (f : J → I) (sur : Function.Surjective f) {g : J→ℝ} {h : I→ℝ}
    (ng : ∀ j,0≤g j) (le : ∀ j,h (f j)≤g j) {z : J} (lt : h (f z)<g z) :
    ∑ i,h i < ∑ j,g j := by
  classical
  let sec (i : I) := if i=f z then z else (sur i).choose
  have hi (i) : f (sec i)=i := by
    unfold sec; split
    · exact (‹i=f z›).symm
    · exact (sur i).choose_spec
  have hz : sec (f z)=z := by simp [sec]
  have inj : Function.Injective sec := Function.LeftInverse.injective hi
  have small : ∑ i,h i < ∑ i,g (sec i) := sum_lt_sum (fun i _ => by simpa only [hi] using le (sec i))
    ⟨f z,mem_univ _,by simpa only [hz] using lt⟩
  apply small.trans_le
  calc ∑ i,g (sec i) = ∑ j ∈ univ.image sec,g j := by rw [sum_image inj.injOn]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => ng j)

namespace Dissimilarity
variable {A B : Dissimilarity I}

theorem bottleneck_mono (inc : ∀ i j, A.dist i j≤B.dist i j) (e f : I×I) :
    A.bottleneck e f ≤ B.bottleneck e f := min_le_min (max_le_max (inc ..) (inc ..)) (max_le_max (inc ..) (inc ..))

theorem integrand_mono (inc : ∀ i j,A.dist i j≤B.dist i j) (t : ℝ) :
    A.integrand t ≤ B.integrand t := theta_mono (fun _ _ h => ⟨h.1,(bottleneck_mono inc ..).trans_lt h.2⟩) (fun _ => inc ..)

theorem code_refines (inc : ∀ i j,A.dist i j≤B.dist i j) (e f : I×I) (eq : B.code e=B.code f) :
    A.code e=A.code f := (A.zero_iff_code ..).1 (le_antisymm ((bottleneck_mono inc ..).trans
      ((B.zero_iff_code ..).2 eq).le) (A.bottleneck_nn ..))

theorem fine_strict (inc : ∀ i j,A.dist i j≤B.dist i j) {i j : I} (lt : A.dist i j<B.dist i j) :
    A.fineScore<B.fineScore := by
  let f (j : B.Types) := A.code (B.rep j)
  have fc (e : I×I) : f (B.code e)=A.code e := code_refines inc _ _ (B.code_rep (B.code e))
  have sur : Function.Surjective f := fun a => ⟨B.code (A.rep a),(fc _).trans (A.code_rep a)⟩
  apply strict_fiber_sum f sur (g:=B.classWeight) (h:=A.classWeight) (fun _ => B.nn _ _) (z:=B.code (i,j))
  · intro k
    change A.classWeight (A.code (B.rep k))≤B.weight (B.rep k)
    rw [←A.weight_code]
    exact inc _ _
  · rw [fc,←A.weight_code,←B.weight_code]; exact lt

/-- Restricting dissimilarities to any list of object labels, allowing exact repeated labels. -/
def pullback (D : Dissimilarity J) (f : I → J) : Dissimilarity I where
  dist i j := D.dist (f i) (f j)
  diag i := D.diag _
  nn i j := D.nn ..
  symm i j := D.symm ..
  clone i j h := funext fun k => congrFun (D.clone _ _ h) (f k)

def mapPair (f : I → J) (p : I×I) := (f p.1,f p.2)

theorem pullback_le (D : Dissimilarity J) (f : I ↪ J) (t : ℝ) : (D.pullback f).integrand t ≤ D.integrand t := by
  let inc : (I×I) ↪ (J×J) := ⟨mapPair f, fun _ _ h => Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))⟩
  apply theta_embed inc
  · exact fun _ _ h => ⟨fun eq => h.1 (congrArg inc eq),h.2⟩
  · exact fun _ => rfl

theorem self_bottleneck (D : Dissimilarity J) (p : J×J) : D.bottleneck p p=0 :=
  (D.zero_iff_code ..).2 rfl

theorem pullback_eq (D : Dissimilarity J) (f : I→J) (sur : Function.Surjective f) {t : ℝ} (ht : 0<t) :
    (D.pullback f).integrand t = D.integrand t := by
  classical
  let g := Function.surjInv sur
  have fg : Function.RightInverse g f := Function.rightInverse_surjInv sur
  have mapfg (j : J×J) : mapPair f (mapPair g j)=j := Prod.ext (fg _) (fg _)
  apply le_antisymm
  · apply theta_collapse (mapPair f)
    · intro i k ne eq
      exact ⟨ne,by change D.bottleneck (mapPair f i) (mapPair f k)<t; rw [eq,D.self_bottleneck]; exact ht⟩
    · exact fun i k h => ⟨fun e => h.1 (congrArg (mapPair f) e),h.2⟩
    · exact fun _ => rfl
  · let inc : J×J ↪ I×I := ⟨mapPair g,Function.LeftInverse.injective mapfg⟩
    apply theta_embed inc
    · intro i k h
      refine ⟨fun eq => h.1 (congrArg inc eq),?_⟩
      have hh : D.bottleneck (mapPair f (mapPair g i)) (mapPair f (mapPair g k))<t := h.2
      simpa only [mapfg] using hh
    · intro i
      change D.weight i = D.weight (mapPair f (mapPair g i))
      rw [mapfg]

end Dissimilarity
end PairConflictDiversity
