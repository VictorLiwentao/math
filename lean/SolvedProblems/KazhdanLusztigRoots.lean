module
public import SolvedProblems.KazhdanLusztigTauSign
public import SolvedProblems.KazhdanLusztigRule

/-! Specialize every simple root to 1. Although the index type can be
infinite, each root has finite support and its height is nonzero. Only
letters in the input word have to satisfy the phase divisibilities. -/
@[expose] public section
noncomputable section
namespace KLMasks
open scoped Classical
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

def heightMap : (S →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ => 1)

theorem height_pos {x : S →₀ ℝ} (h : 0 < x) : 0 < heightMap x := by
  rw [heightMap,Finsupp.linearCombination_apply]
  apply Finset.sum_pos _ (Finsupp.support_nonempty_iff.mpr h.ne')
  intro i hi
  simp only [smul_eq_mul,mul_one]
  exact lt_of_le_of_ne (h.le i) (Finsupp.mem_support_iff.mp hi).symm

def rootValue (x : W) (i : S) : ℂ :=
  ↑(heightMap (cs.geometricRepresentation x (Finsupp.single i 1)))

theorem rootValue_one (i : S) : rootValue cs 1 i = 1 := by
  simp [rootValue,heightMap]

theorem rootValue_ne (x : W) (i : S) : rootValue cs x i ≠ 0 := by
  rw [rootValue,Ne,Complex.ofReal_eq_zero]
  by_cases h : cs.IsRightDescent x i
  · have hn := height_pos (neg_pos.mpr ((cs.geometricRepresentation_single_neg_iff x i).mpr h))
    rw [map_neg,neg_pos] at hn
    exact hn.ne
  exact (height_pos ((cs.geometricRepresentation_single_pos_iff x i).mpr h)).ne'

theorem rootValue_reflection (x : W) (i s : S) :
    rootValue cs (x * cs.simple i) s = rootValue cs x s +
      2 * Complex.cos ((Real.pi : ℂ) / M i s) * rootValue cs x i := by
  unfold rootValue
  rw [map_mul,Module.End.mul_apply,cs.geometricRepresentation_simple,
    M.geometricReflection_apply,M.geometricForm_single_single,map_sub,map_smul,
    map_sub,map_smul,smul_eq_mul]
  push_cast
  ring

theorem rootColumns_independent {n : ℕ} (w : Fin n → S) (u : W) :
    LinearIndependent ℂ (fun a f : Fiber cs w u => adjusted cs (rootValue cs) w a f) :=
  adjusted_independent cs _ (rootValue_ne cs) w u

namespace Rule
open Moves Paths
variable {m n : ℕ} (w : Fin n → S)

theorem reflect_on_word (x : W) {i s : S} (hi : i ∈ Set.range w) (hs : s ∈ Set.range w) :
    rootValue cs (x * cs.simple i) s = rootValue cs x s +
      pairing (labels w (M := M)) i s * rootValue cs x i := by
  obtain ⟨a,rfl⟩ := hi
  obtain ⟨b,rfl⟩ := hs
  rw [rootValue_reflection,pairing,labels]
  by_cases h : M (w a) (w b) = 0
  · simp [h,label_infinite]
  rw [label_finite _ (divisible M w a b h)]

theorem path_root (v : Fin m → S) (hv : ∀ i, v i ∈ Set.range w) (f : Mask m) (s : S)
    (hs : s ∈ Set.range w) :
    weight (paths (labels w (M := M)) v f s) = rootValue cs (endpoint cs v f) s := by
  induction m generalizing s with
  | zero => simp [paths,weight,endpoint,rootValue_one]
  | succ m ih =>
    have hh := ih (v ∘ Fin.succ) (fun i => hv i.succ) (f ∘ Fin.succ)
    rw [paths,endpoint]
    cases f 0 <;> simp only [Bool.false_eq_true,ite_false,ite_true,step,weight_append,
      weight_shift,hh _ hs,hh _ (hv 0)]
    rw [reflect_on_word cs w _ (hv 0) hs,pairing]
    ring

theorem family_root (v : Fin m → S) (hv : ∀ i, v i ∈ Set.range w) (a f : Mask m) :
    weight (families cs (labels w (M := M)) v a f) = bare cs (rootValue cs) v a f := by
  induction m with
  | zero => simp [weight,families,bare]
  | succ m ih =>
    have hh := ih (v ∘ Fin.succ) (fun i => hv i.succ) (a ∘ Fin.succ) (f ∘ Fin.succ)
    have hp := path_root cs w (v ∘ Fin.succ) (fun i => hv i.succ) (f ∘ Fin.succ) (v 0) (hv 0)
    rw [families,bare]
    cases e : lastDown cs v a <;> cases g : f 0 <;>
      simp [weight_combine,hh,hp,show weight ([] : List (Phase M w)) = 0 by rfl]

end Rule
end KLMasks
