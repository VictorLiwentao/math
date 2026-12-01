module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Sym.Card
public import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section

section
namespace PairConflictDiversity
open Set Finset
open scoped InnerProductSpace
abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

structure Witness {I : Type*} (R : I → I → Prop) where
  dim : ℕ
  handle : E dim
  vec : I → E dim
  norm_handle : ‖handle‖=1
  touch : ∀ i, ⟪handle,vec i⟫_ℝ = ‖vec i‖^2
  ortho : ∀ i j, R i j → ⟪vec i,vec j⟫_ℝ=0
variable {I J : Type*} [Fintype I] [Fintype J]
def score {R : I → I → Prop} (W : Witness R) (w : I → ℝ) := ∑ i,w i*‖W.vec i‖^2
def values (R : I → I → Prop) (w : I → ℝ) : Set ℝ := {a | ∃ W : Witness R, score W w=a}
def theta (R : I → I → Prop) (w : I → ℝ) := sSup (values R w)

def noVertices (R : I → I → Prop) : Witness R where
  dim := 1
  handle := EuclideanSpace.single (0 : Fin 1) 1
  vec := fun _ => 0
  norm_handle := by simp [EuclideanSpace.single]
  touch := by simp
  ortho := by simp

theorem score_zero (R : I → I → Prop) (w : I → ℝ) : (0:ℝ) ∈ values R w :=
  ⟨noVertices R,by unfold score; change ∑ i,w i*‖(0:E 1)‖^2=0; simp⟩

theorem vec_bound {R : I → I → Prop} (W : Witness R) (i : I) : ‖W.vec i‖^2≤1 := by
  have b := real_inner_le_norm W.handle (W.vec i)
  rw [W.touch,W.norm_handle,one_mul] at b
  nlinarith [sq_nonneg (1-‖W.vec i‖)]

theorem score_bound {R : I → I → Prop} (W : Witness R) (w : I → ℝ) : score W w ≤ ∑ i,|w i| := by
  apply sum_le_sum
  intro i _
  have b := mul_le_mul (le_abs_self (w i)) (vec_bound W i) (sq_nonneg _) (abs_nonneg _)
  simpa using b

theorem values_bounded (R : I → I → Prop) (w : I → ℝ) : BddAbove (values R w) :=
  ⟨_, fun _ ⟨W,eq⟩ => eq ▸ score_bound W w⟩

theorem le_theta {R : I → I → Prop} (W : Witness R) (w : I → ℝ) : score W w ≤ theta R w :=
  le_csSup (values_bounded R w) ⟨W,rfl⟩
theorem theta_le {R : I → I → Prop} {w : I → ℝ} {a : ℝ} (h : ∀ W : Witness R, score W w≤a) :
    theta R w≤a := csSup_le ⟨0,score_zero R w⟩ (fun _ ⟨W,eq⟩ => eq ▸ h W)
theorem theta_nonneg (R : I → I → Prop) (w : I → ℝ) : 0≤theta R w :=
  le_csSup (values_bounded R w) (score_zero R w)
theorem theta_bound (R : I → I → Prop) (w : I → ℝ) : theta R w ≤ ∑ i,|w i| := theta_le (fun W => score_bound W w)

theorem theta_mono {R S : I → I → Prop} {w v : I → ℝ} (del : ∀ i j, S i j → R i j) (inc : ∀ i,w i≤v i) :
    theta R w≤theta S v := by
  apply theta_le
  intro W
  let V : Witness S := {W with ortho := fun i j h => W.ortho i j (del i j h)}
  exact (show score W w≤score V v from sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (inc i) (sq_nonneg _)).trans (le_theta V v)

theorem theta_lipschitz (R : I → I → Prop) (w v : I → ℝ) :
    |theta R w-theta R v| ≤ ∑ i,|w i-v i| := by
  have one (a b : I → ℝ) : theta R a ≤ theta R b + ∑ i,|a i-b i| := by
    apply theta_le
    intro W
    have h (i : I) : a i * ‖W.vec i‖^2 ≤ b i * ‖W.vec i‖^2+|a i-b i| := by
      have l := mul_le_mul (le_abs_self (a i-b i)) (vec_bound W i) (sq_nonneg _) (abs_nonneg _)
      nlinarith
    calc score W a ≤ ∑ i,(b i*‖W.vec i‖^2+|a i-b i|) := sum_le_sum (fun i _ => h i)
         _ = score W b + ∑ i,|a i-b i| := sum_add_distrib
         _ ≤ _ := add_le_add (le_theta W b) le_rfl
  exact abs_le.mpr ⟨by simpa only [abs_sub_comm (v _) (w _)] using (show -(∑ i,|v i-w i|) ≤ theta R w-theta R v by linarith [one v w]),
    by linarith [one w v]⟩

theorem empty_theta {R : I → I → Prop} (h : ∀ i j, ¬R i j) {w : I → ℝ} (nw : ∀ i,0≤w i) :
    theta R w=∑ i,w i := by
  let u : E 1 := EuclideanSpace.single 0 1
  have hu : ‖u‖=1 := by simp [u,EuclideanSpace.single]
  let V : Witness R := ⟨1,u,fun _ => u,hu,fun _ => real_inner_self_eq_norm_sq _,fun i j hi => (h i j hi).elim⟩
  apply le_antisymm
  · simpa only [abs_of_nonneg (nw _)] using theta_bound R w
  · simpa [score,V,hu] using le_theta V w

end PairConflictDiversity
end

section
namespace PairConflictDiversity
open Finset Set Matrix
open scoped InnerProductSpace MatrixOrder
variable {I : Type*} [Fintype I]

/-- The distinguished row is the handle; the remaining diagonal agrees with that row. -/
def SDP (R : I→I→Prop) (M : Matrix (Option I) (Option I) ℝ) : Prop :=
  M.PosSemidef ∧ M none none=1 ∧ (∀ i,M none (some i)=M (some i) (some i)) ∧
    ∀ i j,R i j → M (some i) (some j)=0
def matrixObjective (w : I→ℝ) (M : Matrix (Option I) (Option I) ℝ) := ∑ i,w i*M (some i) (some i)

theorem gram_iff_posSemidef (M : Matrix (Option I) (Option I) ℝ) :
    M.PosSemidef ↔ ∃ n : ℕ, ∃ v : Option I → E n, ∀ i j, M i j=⟪v i,v j⟫_ℝ := by
  classical
  constructor
  · intro h
    obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    let e := (Fintype.equivFin (Option I)).symm
    let v (i : Option I) : E (Fintype.card (Option I)) := WithLp.toLp 2 (fun k => B (e k) i)
    refine ⟨_,v,fun i j => ?_⟩
    have eq := congrArg (fun X : Matrix (Option I) (Option I) ℝ => X i j) hb
    change M i j=(Bᴴ*B) i j at eq
    rw [eq,Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,star_trivial,PiLp.inner_apply,v,Real.inner_apply]
    exact (e.sum_comp (fun k => B k i*B k j)).symm.trans (by simp [mul_comm])
  · rintro ⟨k,v,h⟩
    let B : Matrix (Fin k) (Option I) ℝ := fun j i => v i j
    have eq : M=Bᴴ*B := by
      ext i j; rw [h,Matrix.mul_apply]
      have ax (x : Fin k) : Bᴴ i x = v i x := by change star (B x i)=_; simp [B]
      simp_rw [ax]
      simp [B,PiLp.inner_apply,Real.inner_apply,mul_comm]
    rw [eq]; exact Matrix.posSemidef_conjTranspose_mul_self B

theorem theta_objectives (R : I→I→Prop) (w : I→ℝ) :
    values R w = {a | ∃ M, SDP R M ∧ matrixObjective w M=a} := by
  classical
  ext a
  constructor
  · rintro ⟨W,rfl⟩
    let v := Option.elim' W.handle W.vec
    let M : Matrix (Option I) (Option I) ℝ := fun i j => ⟪v i,v j⟫_ℝ
    refine ⟨M,⟨(gram_iff_posSemidef M).2 ⟨W.dim,v,fun _ _ => rfl⟩,?_,?_,?_⟩,?_⟩
    · change ⟪W.handle,W.handle⟫_ℝ=1
      rw [real_inner_self_eq_norm_sq,W.norm_handle]; norm_num
    · intro i; change ⟪W.handle,W.vec i⟫_ℝ=⟪W.vec i,W.vec i⟫_ℝ
      rw [W.touch,real_inner_self_eq_norm_sq]
    · exact W.ortho
    · unfold matrixObjective score; apply sum_congr rfl
      intro i _; change w i*⟪W.vec i,W.vec i⟫_ℝ=_; rw [real_inner_self_eq_norm_sq]
  · rintro ⟨M,⟨pos,handle,touch,orth⟩,rfl⟩
    obtain ⟨k,v,hv⟩ := (gram_iff_posSemidef _).1 pos
    let W : Witness R := ⟨k,v none,fun i => v (some i),by
      rw [hv,real_inner_self_eq_norm_sq] at handle; nlinarith [norm_nonneg (v none)],by
      intro i; rw [←real_inner_self_eq_norm_sq,←hv,←hv,touch],fun i j h => (hv _ _).symm.trans (orth i j h)⟩
    refine ⟨W,?_⟩
    apply sum_congr rfl
    intro i _
    change w i*‖v (some i)‖^2 = w i*M (some i) (some i)
    rw [hv,real_inner_self_eq_norm_sq]

theorem theta_SDP (R : I→I→Prop) (w : I→ℝ) : theta R w=sSup {a | ∃ M,SDP R M ∧ matrixObjective w M=a} :=
  congrArg sSup (theta_objectives R w)

end PairConflictDiversity
end

section
namespace PairConflictDiversity
open Finset Set
open scoped InnerProductSpace
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Embed an old feasible family by assigning zero vectors to all new vertices. -/
theorem theta_embed {R : I → I → Prop} {S : J → J → Prop} (f : I ↪ J) {w : I → ℝ} {v : J → ℝ}
    (edges : ∀ i k, S (f i) (f k) → R i k) (weights : ∀ i,w i=v (f i)) :
    theta R w≤theta S v := by
  classical
  apply theta_le
  intro W
  let V (j : J) := if h : j ∈ Set.range f then W.vec h.choose else 0
  have atf (i : I) : V (f i)=W.vec i := by
    have hi : f i ∈ Set.range f := ⟨i,rfl⟩
    simp only [V,dif_pos hi]
    rw [f.injective hi.choose_spec]
  have out {j : J} (h : j∉Set.range f) : V j=0 := dif_neg h
  let ext : Witness S := ⟨W.dim,W.handle,V,W.norm_handle,by
    intro j
    by_cases h : j∈Set.range f
    · obtain ⟨i,rfl⟩ := h; simpa only [atf] using W.touch i
    · simp [out h],by
    intro j l e
    by_cases hj : j∈Set.range f
    · obtain ⟨i,rfl⟩ := hj
      by_cases hl : l∈Set.range f
      · obtain ⟨k,rfl⟩ := hl
        simpa only [atf] using W.ortho i k (edges i k e)
      · simp [out hl]
    · simp [out hj]⟩
  apply le_trans _ (le_theta ext v)
  change ∑ i, w i*‖W.vec i‖^2 ≤ ∑ j, v j*‖V j‖^2
  apply le_of_eq
  calc ∑ i, w i*‖W.vec i‖^2 = ∑ i,v (f i)*‖V (f i)‖^2 := by simp only [weights,atf]
       _ = ∑ j ∈ univ.image f,v j*‖V j‖^2 := by rw [sum_image f.injective.injOn]
       _ = _ := sum_subset (subset_univ _) (by
         intro j _ h
         have hj : j∉Set.range f := by simpa using h
         simp [out hj])

/-- Aggregate each clique of twins by summing its mutually orthogonal Gram vectors. -/
theorem theta_collapse {R : I → I → Prop} {S : J → J → Prop} (f : I → J) {w : I → ℝ} {v : J → ℝ}
    (clique : ∀ i k,i≠k → f i=f k → R i k)
    (edges : ∀ i k,S (f i) (f k) → R i k) (weights : ∀ i,w i=v (f i)) :
    theta R w≤theta S v := by
  classical
  apply theta_le
  intro W
  let fiber (j : J) := univ.filter (fun i => f i=j)
  let V (j : J) := ∑ i ∈ fiber j,W.vec i
  have member {i : I} {j : J} : i∈fiber j ↔ f i=j := by simp [fiber]
  have sq (j : J) : ‖V j‖^2 = ∑ i ∈ fiber j, ‖W.vec i‖^2 := by
    rw [←real_inner_self_eq_norm_sq]; unfold V; rw [sum_inner]
    apply sum_congr rfl
    intro i hi
    rw [inner_sum]
    calc ∑ k ∈ fiber j,⟪W.vec i,W.vec k⟫_ℝ = ⟪W.vec i,W.vec i⟫_ℝ :=
           sum_eq_single i (by
             intro k hk ne
             exact W.ortho _ _ (clique _ _ ne.symm ((member.mp hi).trans (member.mp hk).symm))) (by simp [hi])
         _ = _ := real_inner_self_eq_norm_sq _
  let ext : Witness S := ⟨W.dim,W.handle,V,W.norm_handle,by
    intro j; rw [sq]; unfold V; rw [inner_sum]; simp_rw [W.touch],by
    intro j l h
    unfold V; rw [sum_inner]
    apply sum_eq_zero
    intro i hi
    rw [inner_sum]
    apply sum_eq_zero
    intro k hk
    exact W.ortho i k (edges i k (by rwa [member.mp hi,member.mp hk]))⟩
  refine le_of_eq_of_le ?_ (le_theta ext v)
  change ∑ i,w i*‖W.vec i‖^2 = ∑ j,v j*‖V j‖^2
  simp only [sq,mul_sum,fiber,sum_filter]
  rw [sum_comm]
  simp [weights]

end PairConflictDiversity
end

section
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
end

section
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
end

section
namespace PairConflictDiversity.Dissimilarity
open Set Finset Filter MeasureTheory
open scoped Topology
variable {I J : Type*} [Fintype I] [Fintype J]

def scaleLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance : IsProbabilityMeasure scaleLaw := ⟨by simp [scaleLaw,Real.volume_Ioc]⟩
def diversity (D : Dissimilarity I) := ∫ t, D.integrand t ∂scaleLaw

theorem measurable_integrand (D : Dissimilarity I) : Measurable D.integrand := by
  classical
  let mask (t : ℝ) (z : (I×I)×(I×I)) : Bool := if D.conflict t z.1 z.2 then true else false
  let read (m : (I×I)×(I×I) → Bool) := theta (fun i j => m (i,j)=true) D.weight
  have m : Measurable mask := by
    apply measurable_pi_lambda
    intro z
    by_cases h : z.1=z.2
    · simp [mask,conflict,h]
    · simp only [mask,conflict,h,ne_eq,not_false_eq_true,true_and]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
  have eq (t : ℝ) : D.integrand t=read (mask t) := by simp [read,mask,integrand]
  exact (funext eq) ▸ (measurable_of_finite read).comp m

theorem integrable_integrand (D : Dissimilarity I) : Integrable D.integrand scaleLaw := by
  apply (integrable_const (∑ i,|D.weight i|)).mono' D.measurable_integrand.aestronglyMeasurable
  exact .of_forall fun t => by
    change ‖theta (D.conflict t) D.weight‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (theta_nonneg ..)]
    exact theta_bound _ _

theorem strict_of_fine {A : Dissimilarity I} {B : Dissimilarity J}
    (le : ∀ t,0<t → A.integrand t≤B.integrand t) (lt : A.fineScore<B.fineScore) :
    A.diversity<B.diversity := by
  have ae0 : ∀ᵐ t ∂scaleLaw, 0<t := (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.1)
  have ale : A.integrand ≤ᵐ[scaleLaw] B.integrand := ae0.mono (fun t ht => le t ht)
  apply lt_of_le_of_ne (integral_mono_ae A.integrable_integrand B.integrable_integrand ale)
  intro eq
  have aeq := (integral_eq_iff_of_ae_le A.integrable_integrand B.integrable_integrand ale).mp eq
  obtain ⟨a,ha,au,av⟩ := A.fine
  obtain ⟨b,hb,bu,bv⟩ := B.fine
  let S := Set.Ioo (0:ℝ) (min a b)
  have incl : S⊆Set.Ioc (0:ℝ) 1 := fun _ h => ⟨h.1,h.2.le.trans ((min_le_left ..).trans au)⟩
  have positive : scaleLaw S ≠ 0 := by
    rw [scaleLaw,Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr incl,Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by simpa using lt_min ha hb))
  have bad : S⊆{t | ¬ A.integrand t=B.integrand t} := by
    intro t h e
    rw [av t h.1 (h.2.trans_le (min_le_left ..)),bv t h.1 (h.2.trans_le (min_le_right ..))] at e
    exact lt.ne e
  exact positive (measure_mono_null bad (ae_iff.mp aeq))

theorem strict_increase {A B : Dissimilarity I} (inc : ∀ i j, A.dist i j≤B.dist i j)
    {i j : I} (lt : A.dist i j<B.dist i j) : A.diversity<B.diversity :=
  strict_of_fine (fun t _ => integrand_mono inc t) (fine_strict inc lt)

theorem clone_invariance (D : Dissimilarity J) (f : I→J) (sur : Function.Surjective f) :
    (D.pullback f).diversity=D.diversity := by
  apply integral_congr_ae
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t h => D.pullback_eq f sur h.1

theorem relabel (D : Dissimilarity J) (e : I ≃ J) : (D.pullback e).diversity=D.diversity :=
  D.clone_invariance e e.surjective

end PairConflictDiversity.Dissimilarity
end

section
namespace PairConflictDiversity
open Set Finset Matrix
variable {I : Type*} [Fintype I]

theorem discard {R : I→I→Prop} {w : I→ℝ} (p : I→Prop) [DecidablePred p] (zero : ∀ i,¬p i→w i=0) :
    theta R w = theta (fun i j : Subtype p => R i j) (fun i : Subtype p => w i) := by
  classical
  apply le_antisymm _ (theta_embed (Function.Embedding.subtype p) (fun _ _ h => h) (fun _ => rfl))
  apply theta_le
  intro W
  let X : Witness (fun i j : Subtype p => R i j) :=
    ⟨W.dim,W.handle,fun i => W.vec i,W.norm_handle,fun i => W.touch i,fun i j h => W.ortho i j h⟩
  apply le_trans _ (le_theta X _)
  apply le_of_eq
  have s := Fintype.sum_subtype_add_sum_subtype p (fun i => w i*‖W.vec i‖^2)
  have z : ∑ i : {i // ¬p i}, w i.1 * ‖W.vec i.1‖^2=0 := sum_eq_zero fun i _ => by rw [zero _ i.2,zero_mul]
  rw [z,add_zero] at s
  exact s.symm

namespace Dissimilarity
abbrev Ordered (I : Type*) := {p : I×I // p.1≠p.2}
abbrev Unordered (I : Type*) := {p : Sym2 I // ¬p.IsDiag}
def forgetOrder (e : Ordered I) : Unordered I := ⟨s(e.val.1,e.val.2),fun h => e.2 (Sym2.mk_isDiag_iff.mp h)⟩
def orient (q : Unordered I) : Ordered I := ⟨q.val.out,fun h => q.2 (Sym2.mk_fst_out_snd_out q.val ▸ Sym2.mk_isDiag_iff.mpr h)⟩
theorem forget_orient (q : Unordered I) : forgetOrder (orient q)=q := Subtype.ext (Sym2.mk_fst_out_snd_out _)
theorem orient_inj : Function.Injective (orient (I:=I)) := Function.LeftInverse.injective forget_orient
theorem same_order {e f : Ordered I} (h : forgetOrder e=forgetOrder f) : e.val=f.val ∨ e.val=f.val.swap :=
  Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h)
theorem right_swap (D : Dissimilarity I) (e f : I×I) : D.bottleneck e f.swap=D.bottleneck e f := min_comm ..
theorem left_swap (D : Dissimilarity I) (e f : I×I) : D.bottleneck e.swap f=D.bottleneck e f := by
  simp [bottleneck,max_comm,min_comm]
theorem same_bottleneck (D : Dissimilarity I) {e e' f f' : Ordered I} (h : forgetOrder e=forgetOrder e') (h' : forgetOrder f=forgetOrder f') :
    D.bottleneck e.val f.val=D.bottleneck e'.val f'.val := by
  rcases same_order h with a|a <;> rcases same_order h' with b|b <;> simp [a,b,left_swap,right_swap]

def uw (D : Dissimilarity I) (i : Unordered I) := D.weight (orient i).val
def ug (D : Dissimilarity I) (t : ℝ) (i j : Unordered I) := i≠j ∧ D.bottleneck (orient i).val (orient j).val<t

theorem unordered_theta (D : Dissimilarity I) [DecidableEq I] {t : ℝ} (ht : 0<t) :
    D.integrand t=theta (D.ug t) D.uw := by
  change theta (D.conflict t) D.weight=_
  rw [discard (fun p : I×I => p.1≠p.2) (by intro i h; change D.dist i.1 i.2=0; rw [not_not.mp h,D.diag])]
  apply le_antisymm
  · apply theta_collapse forgetOrder
    · intro i j ne eq
      refine ⟨fun h => ne (Subtype.ext h),?_⟩
      rw [D.same_bottleneck eq (rfl : forgetOrder j=forgetOrder j),D.self_bottleneck]; exact ht
    · intro i j e
      have same : D.bottleneck i.val j.val=D.bottleneck (orient (forgetOrder i)).val (orient (forgetOrder j)).val :=
        D.same_bottleneck (forget_orient _).symm (forget_orient _).symm
      exact ⟨fun h => e.1 (congrArg forgetOrder (Subtype.ext h)),same.trans_lt e.2⟩
    · intro i
      rcases same_order (forget_orient (forgetOrder i)) with eq|eq
      · exact congrArg D.weight eq.symm
      · exact (D.swapWeight i.val).symm.trans (congrArg D.weight eq.symm)
  · let incl : Unordered I ↪ Ordered I := ⟨orient,orient_inj⟩
    apply theta_embed incl
    · intro i j h; exact ⟨fun eq => h.1 (congrArg (fun q => (orient q).val) eq),h.2⟩
    · exact fun _ => rfl

theorem unordered_SDP (D : Dissimilarity I) [DecidableEq I] {t : ℝ} (ht : 0<t) :
    D.integrand t = sSup {a | ∃ M,SDP (D.ug t) M ∧ matrixObjective D.uw M=a} :=
  (D.unordered_theta ht).trans (theta_SDP ..)

theorem program_order [DecidableEq I] : Fintype.card (Option (Unordered I))=(Fintype.card I).choose 2 + 1 := by
  rw [Fintype.card_option]
  exact congrArg (· + 1) (Sym2.card_subtype_not_diag (α:=I))

end Dissimilarity
end PairConflictDiversity
end

section
namespace PairConflictDiversity.Dissimilarity
open Set Finset MeasureTheory
variable {I : Type*} [Fintype I] [DecidableEq I]

def cuts (D : Dissimilarity I) : Finset ℝ :=
  insert 1 <| (Finset.univ.image D.uw).filter fun x => 0<x ∧ x<1
def earlier (D : Dissimilarity I) (s : ℝ) : Finset ℝ := insert 0 (D.cuts.filter (·<s))
def previous (D : Dissimilarity I) (s : ℝ) : ℝ := (D.earlier s).max' ⟨0,mem_insert_self ..⟩
def midpoint (D : Dissimilarity I) (s : ℝ) := (D.previous s+s)/2
def cell (D : Dissimilarity I) (s : ℝ) := Set.Ioc (D.previous s) s

theorem card_cuts (D : Dissimilarity I) : D.cuts.card≤(Fintype.card I).choose 2 + 1 := by
  classical
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  exact (card_filter_le ..).trans (card_image_le.trans (by rw [card_univ]; exact (Sym2.card_subtype_not_diag (α:=I)).le))

theorem cuts_range (D : Dissimilarity I) {s : ℝ} (hs : s∈D.cuts) : 0<s ∧ s≤1 := by
  rcases mem_insert.mp hs with rfl|h
  · norm_num
  · have h' := (mem_filter.mp h).2; exact ⟨h'.1,h'.2.le⟩
theorem previous_nonneg (D : Dissimilarity I) (s : ℝ) : 0≤D.previous s :=
  le_max' _ _ (mem_insert_self ..)
theorem previous_lt (D : Dissimilarity I) {s : ℝ} (hs : s∈D.cuts) : D.previous s<s := by
  have p : D.previous s∈D.earlier s := max'_mem ..
  rcases mem_insert.mp p with h|h
  · rw [h]; exact (D.cuts_range hs).1
  · exact (mem_filter.mp h).2
theorem gap (D : Dissimilarity I) {s a : ℝ} (ha : a∈D.cuts) (lt : a<s) : a≤D.previous s :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,lt⟩))

theorem bottleneck_entry (D : Dissimilarity I) (e f : I×I) :
    ∃ i j, D.bottleneck e f=D.dist i j := by
  unfold bottleneck; simp only [min_def,max_def]; split_ifs <;> exact ⟨_,_,rfl⟩

theorem cuts_of_bottleneck (D : Dissimilarity I) {e f : I×I} (lo : 0<D.bottleneck e f) (hi : D.bottleneck e f<1) :
    D.bottleneck e f∈D.cuts := by
  classical
  obtain ⟨i,j,h⟩ := D.bottleneck_entry e f
  have ne : i≠j := by intro eq; rw [h,eq,D.diag] at lo; exact lt_irrefl _ lo
  let p : Ordered I := ⟨(i,j),ne⟩
  have val : D.uw (forgetOrder p)=D.dist i j := by
    rcases same_order (forget_orient (forgetOrder p)) with eq|eq
    · exact congrArg D.weight eq
    · exact (congrArg D.weight eq).trans (D.symm ..)
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,val.trans h.symm⟩,lo,hi⟩)

theorem cell_unique (D : Dissimilarity I) {s b t : ℝ} (hs : s∈D.cuts) (hb : b∈D.cuts)
    (x : t∈D.cell s) (y : t∈D.cell b) : s=b := by
  rcases lt_trichotomy s b with a|a|a
  · exact False.elim ((not_lt.mpr (x.2.trans (D.gap hs a))) y.1)
  · exact a
  · exact False.elim ((not_lt.mpr (y.2.trans (D.gap hb a))) x.1)

theorem cell_cover (D : Dissimilarity I) {t : ℝ} (ht : t∈Set.Ioc 0 1) :
    ∃ s∈D.cuts,t∈D.cell s := by
  classical
  let T := D.cuts.filter (t≤·)
  have one : 1∈T := mem_filter.mpr ⟨mem_insert_self ..,ht.2⟩
  let s := T.min' ⟨1,one⟩
  have mem : s∈T := min'_mem ..
  have sm := mem_filter.mp mem
  refine ⟨s,sm.1,?_,sm.2⟩
  have p : D.previous s∈D.earlier s := max'_mem ..
  rcases mem_insert.mp p with h|h
  · rw [h]; exact ht.1
  · have h' := mem_filter.mp h
    by_contra! n
    have hmin : s≤D.previous s := min'_le _ _ (mem_filter.mpr ⟨h'.1,n⟩ : D.previous s∈T)
    exact (not_lt.mpr hmin) h'.2

theorem cell_const (D : Dissimilarity I) {s t : ℝ} (hs : s∈D.cuts) (ht : t∈D.cell s) :
    D.integrand t = D.integrand (D.midpoint s) := by
  have m : D.midpoint s∈D.cell s := by
    have h := D.previous_lt hs
    exact ⟨by dsimp [midpoint]; linarith,by dsimp [midpoint]; linarith⟩
  suffices R : D.conflict t=D.conflict (D.midpoint s) from congrArg (fun R => theta R D.weight) R
  funext e f
  apply propext; apply and_congr_right; intro _
  by_cases h : D.bottleneck e f<s
  · have v : D.bottleneck e f≤D.previous s := by
      by_cases pos : 0<D.bottleneck e f
      · exact D.gap (D.cuts_of_bottleneck pos (h.trans_le (D.cuts_range hs).2)) h
      · exact (le_of_not_gt pos).trans (D.previous_nonneg _)
    exact iff_of_true (v.trans_lt ht.1) (v.trans_lt m.1)
  · exact iff_of_false (fun e => h (e.trans_le ht.2)) (fun e => h (e.trans_le m.2))

theorem quadrature (D : Dissimilarity I) :
    D.diversity = ∑ s∈D.cuts,(s-D.previous s)*D.integrand (D.midpoint s) := by
  classical
  let F (s : ℝ) := (D.cell s).indicator (fun _ => D.integrand (D.midpoint s))
  have eq : D.integrand =ᵐ[scaleLaw] fun t => ∑ s∈D.cuts,F s t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    obtain ⟨s,hs,m⟩ := D.cell_cover ht
    rw [sum_eq_single s (fun b hb ne => indicator_of_notMem (fun h => ne (D.cell_unique hb hs h m)) _)
      (by simp [hs])]
    exact (D.cell_const hs m).trans (indicator_of_mem m (fun _ => D.integrand (D.midpoint s))).symm
  unfold diversity
  have hi (s : ℝ) (_ : s∈D.cuts) : Integrable (F s) scaleLaw :=
    (integrable_const _).indicator measurableSet_Ioc
  rw [integral_congr_ae eq,integral_finsetSum D.cuts hi]
  apply sum_congr rfl
  intro s hs
  have sub : D.cell s ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc (D.previous_nonneg _) (D.cuts_range hs).2
  rw [show (∫ t,F s t ∂scaleLaw)=scaleLaw.real (D.cell s)*D.integrand (D.midpoint s) by
    simpa only [F,cell,smul_eq_mul] using integral_indicator_const (μ:=scaleLaw) (D.integrand (D.midpoint s)) (measurableSet_Ioc (a:=D.previous s) (b:=s))]
  congr 1
  have meas : MeasurableSet (D.cell s) := measurableSet_Ioc
  rw [measureReal_def,scaleLaw,Measure.restrict_apply meas,Set.inter_eq_left.mpr sub]
  change (volume (Set.Ioc (D.previous s) s)).toReal=s-D.previous s
  rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (D.previous_lt hs).le)]

end PairConflictDiversity.Dissimilarity
end

section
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
end

section
namespace PairConflictDiversity.Dissimilarity
open Finset Set Filter MeasureTheory
open scoped Topology
variable {I : Type*} [Fintype I]

/-- Entrywise convergence implies convergence of the threshold integral even if some point
types collide in the limit. Allow any countably generated filter of arrays. -/
theorem continuous_entries {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (D : Dissimilarity I)
    (A : ι → Dissimilarity I) (h : ∀ i j,Tendsto (fun n => (A n).dist i j) l (𝓝 (D.dist i j))) :
    Tendsto (fun n => (A n).diversity) l (𝓝 D.diversity) := by
  classical
  letI : NullSingletonClass scaleLaw := by unfold scaleLaw; infer_instance
  let b : ℝ := ∑ i,|D.weight i|
  have each (e f : I×I) : Tendsto (fun n => (A n).bottleneck e f) l (𝓝 (D.bottleneck e f)) :=
    ((h ..).max (h ..)).min ((h ..).max (h ..))
  have sums : Tendsto (fun n => ∑ i,|(A n).weight i|) l (𝓝 b) :=
    tendsto_finset_sum _ fun i _ => (h i.1 i.2).abs
  have gaps : Tendsto (fun n => ∑ i,|(A n).weight i-D.weight i|) l (𝓝 0) := by
    have g (i : I×I) : Tendsto (fun n => |(A n).weight i-D.weight i|) l (𝓝 0) := by
      simpa [weight] using ((h i.1 i.2).sub (tendsto_const_nhds (x:=D.weight i))).abs
    simpa using (tendsto_finset_sum Finset.univ (fun i _ => g i))
  let thresholds := Set.range (fun z : (I×I)×(I×I) => D.bottleneck z.1 z.2)
  have null : scaleLaw thresholds=0 := (Set.finite_range _).countable.measure_zero _
  have off : ∀ᵐ t ∂scaleLaw,t∉thresholds := by simpa [ae_iff] using null
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => b+1)
  · exact .of_forall fun n => (A n).measurable_integrand.aestronglyMeasurable
  · filter_upwards [sums.eventually_lt_const (show b<b+1 by linarith)] with n hn
    apply Eventually.of_forall
    intro t
    change ‖theta ((A n).conflict t) (A n).weight‖≤b+1
    rw [Real.norm_eq_abs,abs_of_nonneg (theta_nonneg ..)]
    exact (theta_bound _ _).trans hn.le
  · exact integrable_const _
  · filter_upwards [off] with t ht
    have stable (e f : I×I) : ∀ᶠ n in l, ((A n).bottleneck e f<t ↔ D.bottleneck e f<t) := by
      have ne : D.bottleneck e f≠t := fun eq => ht ⟨(e,f),eq⟩
      rcases lt_or_gt_of_ne ne with a|a
      · filter_upwards [(each e f).eventually_lt_const a] with n b; simp [a,b]
      · filter_upwards [(each e f).eventually_const_lt a] with n b; simp [not_lt.mpr a.le,not_lt.mpr b.le]
    have graphs : ∀ᶠ n in l, (A n).conflict t=D.conflict t := by
      have all : ∀ᶠ n in l,∀ e f, ((A n).bottleneck e f<t ↔ D.bottleneck e f<t) :=
        Filter.eventually_all.mpr fun e => Filter.eventually_all.mpr (stable e)
      filter_upwards [all] with n h
      funext e f; exact propext (and_congr_right fun _ => h e f)
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds gaps
    · exact .of_forall fun _ => dist_nonneg
    · filter_upwards [graphs] with n hn
      change Dist.dist (theta ((A n).conflict t) (A n).weight) (theta (D.conflict t) D.weight) ≤ _
      rw [Real.dist_eq,hn]
      exact theta_lipschitz ..
end PairConflictDiversity.Dissimilarity
end

section
namespace PairConflictDiversity
open Set Finset MeasureTheory
open scoped InnerProductSpace
variable {I : Type*} [Fintype I]

theorem single_weight {R : I→I→Prop} (irr : ∀ i,¬R i i) (w : I→ℝ) (j : I) : w j≤theta R w := by
  classical
  let u : E 1 := EuclideanSpace.single 0 1
  have hu : ‖u‖=1 := by simp [u,EuclideanSpace.single]
  let v (i : I) := if i=j then u else 0
  let W : Witness R := ⟨1,u,v,hu,fun i => by
    by_cases h : i=j
    · simp [v,h,real_inner_self_eq_norm_sq]
    · simp [v,h],fun i k e => by
    by_cases a : i=j <;> by_cases b : k=j
    · subst i; subst k; exact (irr _ e).elim
    all_goals simp [v,a,b]⟩
  apply le_trans _ (le_theta W w)
  change w j≤∑ i,w i*‖v i‖^2
  rw [sum_eq_single j (fun k _ ne => by simp [v,ne]) (by simp)]
  simp [v,hu]

namespace Dissimilarity
variable [DecidableEq I]
theorem entry_le_diversity (D : Dissimilarity I) (i j : I) : D.dist i j≤D.diversity := by
  have h := integral_mono (μ:=scaleLaw) (integrable_const (D.dist i j)) D.integrable_integrand
    (fun t => single_weight (R:=D.conflict t) (fun k h => h.1 rfl) D.weight (i,j))
  simpa only [integral_const,probReal_univ,one_smul,diversity] using h

theorem widths_sum (D : Dissimilarity I) : ∑ s∈D.cuts,(s-D.previous s)=1 := by
  classical
  let F (s : ℝ) := (D.cell s).indicator (fun _ => (1:ℝ))
  have eq : (fun _ : ℝ => (1:ℝ)) =ᵐ[scaleLaw] fun t => ∑ s∈D.cuts,F s t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    obtain ⟨s,hs,m⟩ := D.cell_cover ht
    rw [sum_eq_single s (fun b hb ne => indicator_of_notMem (fun h => ne (D.cell_unique hb hs h m)) _)
      (by simp [hs])]
    exact (indicator_of_mem m (fun _ => (1:ℝ))).symm
  have h := integral_congr_ae eq
  have hi (s : ℝ) (_ : s∈D.cuts) : Integrable (F s) scaleLaw := (integrable_const _).indicator measurableSet_Ioc
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum D.cuts hi] at h
  apply Eq.trans _ h.symm
  apply sum_congr rfl
  intro s hs
  have sub : D.cell s⊆Set.Ioc 0 1 := Set.Ioc_subset_Ioc (D.previous_nonneg _) (D.cuts_range hs).2
  change _ = ∫ t,(D.cell s).indicator (fun _ => (1:ℝ)) t ∂scaleLaw
  have meas : MeasurableSet (D.cell s) := measurableSet_Ioc
  rw [integral_indicator_const _ meas,smul_eq_mul,mul_one,measureReal_def,scaleLaw,
    Measure.restrict_apply meas,Set.inter_eq_left.mpr sub]
  change _ = (volume (Set.Ioc (D.previous s) s)).toReal
  rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (D.previous_lt hs).le)]

theorem relative_error (D : Dissimilarity I) {ε : ℝ} (he : 0≤ε) (i j : I) (estimate : ℝ→ℝ)
    (precision : ∀ s∈D.cuts,|estimate s-D.integrand (D.midpoint s)|≤ε*D.dist i j) :
    |(∑ s∈D.cuts,(s-D.previous s)*estimate s)-D.diversity|≤ε*D.diversity := by
  nth_rw 1 [D.quadrature]
  rw [←sum_sub_distrib]
  have bound (s : ℝ) (hs : s∈D.cuts) :
      |(s-D.previous s)*estimate s-(s-D.previous s)*D.integrand (D.midpoint s)| ≤ (s-D.previous s)*(ε*D.dist i j) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (D.previous_lt hs).le)]
    exact mul_le_mul_of_nonneg_left (precision s hs) (sub_nonneg.mpr (D.previous_lt hs).le)
  calc _ ≤ ∑ s∈D.cuts, |(s-D.previous s)*estimate s-(s-D.previous s)*D.integrand (D.midpoint s)| :=
         abs_sum_le_sum_abs _ _
       _ ≤ _ := sum_le_sum bound
       _ = ε*D.dist i j := by rw [←sum_mul,D.widths_sum,one_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_left (D.entry_le_diversity i j) he

theorem rational_grid (D : Dissimilarity I) (rat : ∀ i j,∃ q : ℚ,(q:ℝ)=D.dist i j) {s : ℝ} (hs : s∈D.cuts) :
    (∃ q : ℚ,(q:ℝ)=s) ∧ (∃ q : ℚ,(q:ℝ)=D.midpoint s) ∧ ∃ q : ℚ,(q:ℝ)=s-D.previous s := by
  have cut {x : ℝ} (hx : x∈D.cuts) : ∃ q : ℚ,(q:ℝ)=x := by
    rcases mem_insert.mp hx with eq|mem
    · exact ⟨1,by simp [eq]⟩
    · obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp mem).1
      rw [←hj]; exact rat _ _
  obtain ⟨s',rfl⟩ := cut hs
  have prior : ∃ q : ℚ,(q:ℝ)=D.previous s' := by
    have mem : D.previous s'∈D.earlier s' := max'_mem ..
    rcases mem_insert.mp mem with h|h
    · exact ⟨0,by simp [h]⟩
    · exact cut (mem_filter.mp h).1
  obtain ⟨p,hp⟩ := prior
  refine ⟨⟨s',rfl⟩,⟨(p+s')/2,?_⟩,⟨s'-p,?_⟩⟩ <;> simp [midpoint,←hp]

end Dissimilarity
end PairConflictDiversity
end

section
namespace PairConflictDiversity
open Set Matrix
open scoped MatrixOrder InnerProductSpace
variable {I : Type*} [Fintype I]
local notation "Mat" => Matrix (Option I) (Option I) ℝ

theorem SDP_entry_bound {R : I→I→Prop} {M : Mat} (h : SDP R M) (i j) : |M i j|≤1 := by
  obtain ⟨_,v,eq⟩ := (gram_iff_posSemidef _).1 h.1
  have hn : ‖v none‖=1 := by
    have e := h.2.1
    rw [eq,real_inner_self_eq_norm_sq] at e
    nlinarith [norm_nonneg (v none)]
  have bound (i : Option I) : ‖v i‖ ≤ 1 := by
    cases i with
    | none => exact hn.le
    | some i =>
      have e := h.2.2.1 i
      rw [eq,eq,real_inner_self_eq_norm_sq] at e
      have b := real_inner_le_norm (v none) (v (some i))
      rw [e,hn,one_mul] at b
      nlinarith [sq_nonneg (1-‖v (some i)‖)]
  rw [eq]
  exact (abs_real_inner_le_norm ..).trans (by simpa using mul_le_mul (bound i) (bound j) (norm_nonneg _) zero_le_one)

theorem SDP_compact (R : I→I→Prop) : IsCompact {M : Mat | SDP R M} := by
  classical
  have cont (i j : Option I) : Continuous (fun M : Mat => M i j) := by fun_prop
  have closed : IsClosed {M : Mat | SDP R M} := by
    have h₁ : IsClosed {M : Mat | ∀ (i : I),M none (some i)=M (some i) (some i)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (cont none (some i)) (cont (some i) (some i))
    have h₂ : IsClosed {M : Mat | ∀ (i j : I),R i j → M (some i) (some j)=0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (cont (some i) (some j)) continuous_const
    exact Matrix.posSemidef_is_closed.inter ((isClosed_eq (cont none none) continuous_const).inter (h₁.inter h₂))
  let box := univ.pi (fun _ : Option I => univ.pi (fun _ : Option I => Icc (-1:ℝ) 1))
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hc.of_isClosed_subset closed
  exact fun M h i _ j _ => abs_le.mp (SDP_entry_bound h i j)

theorem theta_attained (R : I→I→Prop) (w : I→ℝ) :
    ∃ M,SDP R M ∧ matrixObjective w M=theta R w := by
  have nonempty := score_zero R w
  rw [theta_objectives] at nonempty
  obtain ⟨A,hA,_⟩ := nonempty
  have cont : Continuous (matrixObjective (I:=I) w) := by unfold matrixObjective; fun_prop
  obtain ⟨M,hM,hi⟩ := (SDP_compact R).exists_isMaxOn ⟨A,hA⟩ cont.continuousOn
  refine ⟨M,hM,le_antisymm ?_ ?_⟩
  · apply le_csSup (values_bounded R w)
    rw [theta_objectives]; exact ⟨M,hM,rfl⟩
  · apply csSup_le ⟨0,score_zero R w⟩
    intro a ha
    rw [theta_objectives] at ha
    obtain ⟨B,hB,rfl⟩ := ha
    exact hi hB

end PairConflictDiversity
end

section
namespace PairConflictDiversity.Dissimilarity
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- On the actual unordered off-diagonal pairs each threshold program attains its value. -/
theorem exists_optimum (D : Dissimilarity I) {t : ℝ} (ht : 0<t) :
    ∃ M,SDP (D.ug t) M ∧ matrixObjective D.uw M=D.integrand t := by
  rw [D.unordered_theta ht]
  exact theta_attained .. 

end PairConflictDiversity.Dissimilarity
end
