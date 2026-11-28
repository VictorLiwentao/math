module

public import SolvedProblems.ScalarChainShapes
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace ScalarChain
noncomputable section

/-- One first scalar hidden layer followed by k further scalar layers. -/
structure Param (d q k : ℕ) where
  weight : Fin d → ℝ
  firstBias : ℝ
  layers : List (ℝ × ℝ)
  length_eq : layers.length = k
  outWeight : Fin q → ℝ
  outBias : Fin q → ℝ

def Param.input {d q k} (p : Param d q k) (x : Fin d → ℝ) := (∑ j, p.weight j*x j) + p.firstBias
def Param.eval {d q k} (p : Param d q k) (x : Fin d → ℝ) (i : Fin q) :=
  p.outWeight i * chain p.layers (relu (p.input x)) + p.outBias i

def second (m : Option ℝ) : ℝ × ℝ := match m with
  | none => (1,0)
  | some b => (-1,relu b)

theorem second_output (m : Option ℝ) (z : ℝ) :
    ramp m z = (match m with | none => (1:ℝ) | some _ => -1) *
      relu ((second m).1*relu z+(second m).2) + (match m with | none => 0 | some b => relu b) := by
  cases m with
  | none => simp [ramp,second,relu]
  | some b =>
    simp only [second,ramp,neg_one_mul]
    unfold relu
    by_cases h : max 0 z ≤ max 0 b
    · rw [min_eq_left h,max_eq_right (show 0 ≤ -(max 0 z)+max 0 b by linarith)]
      ring
    · rw [min_eq_right (le_of_not_ge h),max_eq_left (show -(max 0 z)+max 0 b ≤ 0 by linarith)]
      ring

theorem passthrough (j : ℕ) (h : ℝ) (hh : 0 ≤ h) : chain (List.replicate j (1,0)) h = h := by
  induction j with
  | zero => rfl
  | succ j ih => simpa [List.replicate_succ,chain,relu,max_eq_right hh] using ih

theorem shortened {d q k} (p : Param d q k) (hq : 0 < q) :
    ∃ (w : Fin d → ℝ) (c : ℝ) (l : ℝ × ℝ) (a b : Fin q → ℝ),
      (∃ i, a i ≠ 0) ∧ ∀ x i, p.eval x i = a i * relu (l.1*relu ((∑ j, w j*x j)+c)+l.2)+b i := by
  obtain ⟨s,hs⟩ := normal_form p.layers
  let sg : ℝ := match s.cap with | none => 1 | some _ => -1
  let off : ℝ := match s.cap with | none => 0 | some b => relu b
  let a i := p.outWeight i*s.slope*sg
  let b i := p.outWeight i*(s.slope*off+s.bias)+p.outBias i
  have ev (x i) : p.eval x i = a i * relu ((second s.cap).1*relu ((∑ j, p.weight j*x j)+(p.firstBias-s.start))+(second s.cap).2)+b i := by
    unfold Param.eval
    rw [hs]
    unfold Shape.eval
    rw [second_output]
    dsimp [a,b,Param.input,sg,off]
    rw [show (∑ j, p.weight j*x j)+p.firstBias-s.start=(∑ j, p.weight j*x j)+(p.firstBias-s.start) by ring]
    ring
  by_cases h : ∃ i, a i ≠ 0
  · exact ⟨p.weight,p.firstBias-s.start,second s.cap,a,b,h,ev⟩
  · push Not at h
    exact ⟨fun _ => 0,0,(0,0),fun _ => 1,b,⟨⟨0,hq⟩,one_ne_zero⟩,fun x i => by simp [ev,h,relu]⟩

/-- Every nonempty fiber at depth 3+j contains a positive-real family
of realizations having pairwise distinct output biases. -/
theorem continuum_fiber {d q j : ℕ} (p : Param d q (j+2)) (hq : 0 < q) :
    ∃ F : Set.Ioi (0:ℝ) → Param d q (j+2),
      (∀ t, (F t).eval = p.eval) ∧ Function.Injective (fun t => (F t).outBias) := by
  obtain ⟨w,c,l,a,b,⟨i,hi⟩,ev⟩ := shortened p hq
  let F (t : Set.Ioi (0:ℝ)) : Param d q (j+2) :=
    ⟨w,c,l :: (List.replicate j (1,0) ++ [(1,t.val)]),by simp [Nat.add_assoc],a,fun z => b z-a z*t.val⟩
  refine ⟨F,fun t => ?_,fun {t u} e => ?_⟩
  · funext x k
    rw [ev]
    let h := relu (l.1*relu ((∑ i, w i*x i)+c)+l.2)
    have hh : 0 ≤ h := le_max_left .. 
    change a k * chain (List.replicate j (1,0) ++ [(1,t.val)]) h + (b k-a k*t.val) = a k*h+b k
    rw [chain,List.foldl_append,show (List.replicate j ((1,0):ℝ×ℝ)).foldl (fun h l => relu (l.1*h+l.2)) h = h from passthrough j h hh]
    simp [relu, max_eq_right (add_nonneg hh t.property.le)]
    ring
  · have he := congrFun e i
    change b i-a i*t.val=b i-a i*u.val at he
    apply Subtype.ext
    exact (mul_left_cancel₀ hi (by linarith : a i*t.val=a i*u.val))

/-- The conclusion holds for every parameter equivalence preserving the
output bias, in particular permutations and positive hidden rescalings. -/
theorem quotient_fiber {d q j : ℕ} (p : Param d q (j+2)) (hq : 0 < q)
    (R : Setoid (Param d q (j+2))) (invariant : ∀ x y, R.r x y → x.outBias = y.outBias) :
    Nonempty (Set.Ioi (0:ℝ) ↪ {v : Quotient R // ∃ x, Quotient.mk R x = v ∧ x.eval = p.eval}) := by
  obtain ⟨F,hF,inj⟩ := continuum_fiber p hq
  exact ⟨⟨fun t => ⟨Quotient.mk R (F t),F t,rfl,hF t⟩,
    fun {t u} he => inj (invariant _ _ (Quotient.exact (congrArg Subtype.val he)))⟩⟩

end
end ScalarChain
