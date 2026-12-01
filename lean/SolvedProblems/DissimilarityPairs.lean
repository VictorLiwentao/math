module

public import SolvedProblems.PairConflictTransfers
public import Mathlib.Data.Sym.Sym2

@[expose] public section
noncomputable section
namespace PairConflictDiversity
open Finset Set
structure Dissimilarity (I : Type*) where
  dist : I → I → ℝ
  symm : ∀ i j, dist i j=dist j i
  nn : ∀ i j, 0≤dist i j
  diag : ∀ i, dist i i=0
  clone : ∀ i j, dist i j=0 → dist i=dist j
variable {I J : Type*}
namespace Dissimilarity

def weight (D : Dissimilarity I) (e : I×I) := D.dist e.1 e.2
def bottleneck (D : Dissimilarity I) (e f : I×I) :=
  min (max (D.dist e.1 f.1) (D.dist e.2 f.2)) (max (D.dist e.1 f.2) (D.dist e.2 f.1))
def conflict (D : Dissimilarity I) (t : ℝ) (e f : I×I) := e≠f ∧ D.bottleneck e f<t
def key (D : Dissimilarity I) (e : I×I) : Sym2 (I→ℝ) := s(D.dist e.1,D.dist e.2)
def Types (D : Dissimilarity I) := Set.range D.key
def code (D : Dissimilarity I) (e : I×I) : D.Types := ⟨D.key e,e,rfl⟩
def rep (D : Dissimilarity I) (j : D.Types) : I×I := j.property.choose
def classWeight (D : Dissimilarity I) (j : D.Types) := D.weight (D.rep j)
theorem code_rep (D : Dissimilarity I) (j : D.Types) : D.code (D.rep j)=j := Subtype.ext j.property.choose_spec
theorem rep_inj (D : Dissimilarity I) : Function.Injective D.rep :=
  Function.LeftInverse.injective (D.code_rep)
theorem zero_iff_row (D : Dissimilarity I) (i j : I) : D.dist i j=0 ↔ D.dist i=D.dist j := by
  refine ⟨D.clone i j,fun eq => ?_⟩
  exact (congrFun eq j).trans (D.diag j)
theorem swapWeight (D : Dissimilarity I) (e : I×I) : D.weight e.swap=D.weight e := D.symm _ _
theorem weight_key (D : Dissimilarity I) {e f : I×I} (hk : D.key e=D.key f) : D.weight e = D.weight f := by
  have same {a b c k : I} (h : D.dist a = D.dist c) (h' : D.dist b = D.dist k) :
      D.dist a b=D.dist c k := (congrFun h b).trans ((D.symm c b).trans ((congrFun h' c).trans (D.symm k c)))
  rcases Sym2.eq_iff.mp hk with ⟨h,h'⟩|⟨h,h'⟩
  · exact same h h'
  · exact (same h h').trans (D.symm _ _)
theorem weight_code (D : Dissimilarity I) (e : I×I) : D.weight e=D.classWeight (D.code e) :=
  D.weight_key ((congrArg Subtype.val (D.code_rep (D.code e))).symm)
theorem bottleneck_nn (D : Dissimilarity I) (e f : I×I) : 0≤D.bottleneck e f := by
  unfold bottleneck; exact le_min ((D.nn ..).trans (le_max_left ..)) ((D.nn ..).trans (le_max_left ..))
theorem zero_iff_code (D : Dissimilarity I) (e f : I×I) : D.bottleneck e f=0 ↔ D.code e=D.code f := by
  have one (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : max a b≤0 ↔ a=0 ∧ b=0 := by
    rw [max_le_iff]
    exact ⟨fun h => ⟨le_antisymm h.1 ha,le_antisymm h.2 hb⟩,fun ⟨a,b⟩ => ⟨a.le,b.le⟩⟩
  rw [←Subtype.val_inj]
  change D.bottleneck e f=0 ↔ D.key e=D.key f
  rw [show D.bottleneck e f=0 ↔ D.bottleneck e f≤0 from ⟨fun h => h.le,fun h => le_antisymm h (D.bottleneck_nn ..)⟩]
  simp only [bottleneck,key,min_le_iff,one _ _ (D.nn _ _) (D.nn _ _),zero_iff_row,Sym2.eq_iff]
variable [Fintype I]
instance typesFintype (D : Dissimilarity I) : Fintype D.Types := by classical unfold Types; infer_instance

def integrand (D : Dissimilarity I) (t : ℝ) := theta (D.conflict t) D.weight
def fineScore (D : Dissimilarity I) := ∑ j,D.classWeight j

theorem fine_threshold (D : Dissimilarity I) : ∃ a : ℝ, 0<a ∧ a≤1 ∧
    ∀ t,0<t → t<a → ∀ e f : I×I, (D.bottleneck e f<t ↔ D.code e=D.code f) := by
  classical
  let f (z : (I×I)×(I×I)) := if D.bottleneck z.1 z.2=0 then 1 else D.bottleneck z.1 z.2
  let L : Finset ℝ := insert 1 (Finset.univ.image f)
  have ne : L.Nonempty := ⟨1,mem_insert_self ..⟩
  let a := L.min' ne
  have pos : 0<a := by
    have mem : a∈L := min'_mem _ _
    rcases mem_insert.mp mem with h|h
    · rw [h]; norm_num
    · obtain ⟨z,_,hz⟩ := mem_image.mp h; rw [←hz]; unfold f
      split
      · norm_num
      · exact lt_of_le_of_ne (D.bottleneck_nn ..) (Ne.symm ‹_›)
  refine ⟨a,pos,min'_le _ _ (mem_insert_self ..),fun t ht ha e k => ?_⟩
  rw [←zero_iff_code]
  by_cases h : D.bottleneck e k=0
  · simp [h,ht]
  · have low : a≤f (e,k) := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem f (mem_univ _)))
    simp [f,h] at low
    exact iff_of_false (by linarith) h

theorem fine (D : Dissimilarity I) : ∃ a : ℝ,0<a ∧ a≤1 ∧ ∀ t,0<t → t<a → D.integrand t=D.fineScore := by
  classical
  obtain ⟨a,ha,hu,eq⟩ := D.fine_threshold
  refine ⟨a,ha,hu,fun t ht ht' => ?_⟩
  let S (_ _ : D.Types) : Prop := False
  have up : D.integrand t ≤ theta S D.classWeight :=
    theta_collapse D.code (fun i k ne same => ⟨ne,(eq t ht ht' i k).2 same⟩)
      (fun _ _ h => h.elim) D.weight_code
  let inj : D.Types ↪ (I×I) := ⟨D.rep,D.rep_inj⟩
  have down : theta S D.classWeight ≤ D.integrand t := theta_embed inj (by
    intro i j edge
    have equal := (eq t ht ht' (D.rep i) (D.rep j)).1 edge.2
    rw [D.code_rep,D.code_rep] at equal
    exact edge.1 (congrArg D.rep equal)) (fun _ => rfl)
  have empty := empty_theta (R:=S) (fun _ _ => id) (w:=D.classWeight) (fun _ => D.nn _ _)
  exact (le_antisymm up down).trans empty

end Dissimilarity
end PairConflictDiversity
