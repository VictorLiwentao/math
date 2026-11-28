module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation

@[expose] public section

section

namespace ScalarChain
noncomputable section

def relu (x : ℝ) := max 0 x

/-- A scalar ramp with a possibly finite height. -/
def ramp (m : Option ℝ) (z : ℝ) :=
  match m with
  | none => relu z
  | some b => min (relu z) (relu b)

theorem ramp_nonneg (m : Option ℝ) (z : ℝ) : 0 ≤ ramp m z := by
  cases m <;> simp [ramp,relu]

theorem cut_left (m : Option ℝ) (z t : ℝ) (ht : 0 ≤ t) :
    relu (ramp m z-t) = ramp (m.map (·-t)) (z-t) := by
  cases m <;> simp only [ramp,relu,Option.map_some,Option.map_none]
  all_goals simp only [max_def,min_def]; split_ifs <;> linarith

def shorten (m : Option ℝ) (t : ℝ) := match m with
  | none => t
  | some b => min (relu b) t

theorem cut_right (m : Option ℝ) (z t : ℝ) (ht : 0 ≤ t) :
    min (ramp m z) t = ramp (some (shorten m t)) z := by
  cases m <;> simp [ramp,shorten,relu,min_assoc,ht]

structure Shape where
  start : ℝ
  cap : Option ℝ
  slope : ℝ
  bias : ℝ

def Shape.eval (s : Shape) (x : ℝ) := s.slope * ramp s.cap (x-s.start) + s.bias

theorem apply_gate (s : Shape) (w b : ℝ) : ∃ k : Shape, ∀ x, relu (w*s.eval x+b) = k.eval x := by
  let v := w*s.slope
  let u := w*s.bias+b
  have expand (x) : w*s.eval x+b = v*ramp s.cap (x-s.start)+u := by dsimp [Shape.eval,v,u]; ring
  rcases lt_trichotomy v 0 with hn | hz | hp
  · by_cases hu : u ≤ 0
    · refine ⟨⟨0,none,0,0⟩,fun x => ?_⟩
      rw [expand]
      have := mul_nonpos_of_nonpos_of_nonneg hn.le (ramp_nonneg s.cap (x-s.start))
      simp [Shape.eval,relu,max_eq_left (show v*ramp s.cap (x-s.start)+u ≤ 0 by linarith)]
    · let t := -u/v
      have ht : 0 ≤ t := (le_div_iff_of_neg hn).mpr (by linarith)
      have vt : v*t = -u := by dsimp [t]; field_simp [hn.ne]
      refine ⟨⟨s.start,some (shorten s.cap t),v,u⟩,fun x => ?_⟩
      rw [expand]
      change max 0 _ = v * ramp (some (shorten s.cap t)) (x-s.start)+u
      rw [← cut_right _ _ _ ht]
      by_cases h : ramp s.cap (x-s.start) ≤ t
      · rw [min_eq_left h,max_eq_right (by nlinarith [mul_le_mul_of_nonpos_left h hn.le])]
      · rw [min_eq_right (le_of_not_ge h),max_eq_left (by nlinarith [mul_le_mul_of_nonpos_left (le_of_not_ge h) hn.le]),vt]
        ring
  · refine ⟨⟨0,none,0,relu u⟩,fun x => ?_⟩
    rw [expand]
    simp [hz,Shape.eval]
  · by_cases hu : 0 ≤ u
    · refine ⟨⟨s.start,s.cap,v,u⟩,fun x => ?_⟩
      rw [expand]
      exact max_eq_right (add_nonneg (mul_nonneg hp.le (ramp_nonneg _ _)) hu)
    · let t := -u/v
      have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
      have vt : v*t = -u := by dsimp [t]; field_simp [hp.ne']
      refine ⟨⟨s.start+t,s.cap.map (·-t),v,0⟩,fun x => ?_⟩
      rw [expand]
      change max 0 _ = v*ramp _ (x-(s.start+t))+0
      rw [show x-(s.start+t)=x-s.start-t by ring,← cut_left _ _ _ ht,add_zero]
      unfold relu
      by_cases h : 0 ≤ ramp s.cap (x-s.start)-t
      · rw [max_eq_right h,max_eq_right (by nlinarith [mul_nonneg hp.le h])]
        nlinarith
      · rw [max_eq_left (le_of_not_ge h),max_eq_left (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge h)]),mul_zero]

def chain (layers : List (ℝ × ℝ)) (z : ℝ) := layers.foldl (fun h l => relu (l.1*h+l.2)) z

theorem normal_form (layers : List (ℝ × ℝ)) : ∃ s : Shape, ∀ x, chain layers (relu x) = s.eval x := by
  suffices h : ∀ (ls : List (ℝ × ℝ)) (q : Shape), ∃ s : Shape, ∀ x, chain ls (q.eval x) = s.eval x by
    obtain ⟨s,hs⟩ := h layers ⟨0,none,1,0⟩
    exact ⟨s,by simpa [Shape.eval,ramp] using hs⟩
  intro ls
  induction ls with
  | nil => exact fun q => ⟨q,fun _ => rfl⟩
  | cons l ls ih =>
    intro q
    obtain ⟨k,hk⟩ := apply_gate q l.1 l.2
    obtain ⟨s,hs⟩ := ih k
    exact ⟨s,fun x => by change chain ls (relu _) = _; rw [hk,hs]⟩

end
end ScalarChain

end

section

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

end

section

namespace ScalarChain
noncomputable section

/-- Successive positive neuron scalings, with the previous scale divided
out of the incoming weight of the next neuron. -/
inductive ScaledLayers : ℝ → List (ℝ × ℝ) → List (ℝ × ℝ) → ℝ → Prop
  | nil (u : ℝ) : ScaledLayers u [] [] u
  | cons {u t v : ℝ} {s r : List (ℝ × ℝ)} (w b : ℝ) (ht : 0 < t)
      (later : ScaledLayers t s r v) :
      ScaledLayers u ((w,b)::s) ((t/u*w,t*b)::r) v

def Scales {d q k} (p r : Param d q k) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ ScaledLayers u p.layers r.layers v ∧
    (∀ j, r.weight j = u*p.weight j) ∧ r.firstBias = u*p.firstBias ∧
    (∀ i, r.outWeight i = p.outWeight i/v) ∧ r.outBias = p.outBias

def scalingQuotient (d q k : ℕ) : Setoid (Param d q k) := Relation.EqvGen.setoid Scales

theorem quotient_bias {d q k} {p r : Param d q k} (h : (scalingQuotient d q k).r p r) :
    p.outBias = r.outBias := by
  change Relation.EqvGen Scales p r at h
  induction h with
  | rel _ _ step => obtain ⟨_,_,_,_,_,_,_,bias⟩ := step; exact bias.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- Width-one layers have no nontrivial permutations. Modulo their positive
rescalings, every realization fiber has at least the cardinality of (0,∞). -/
theorem rescaling_fibers {d q j} (p : Param d q (j+2)) (hq : 0 < q) :
    Nonempty (Set.Ioi (0:ℝ) ↪ {v : Quotient (scalingQuotient d q (j+2)) //
      ∃ x, Quotient.mk _ x = v ∧ x.eval = p.eval}) :=
  quotient_fiber p hq _ (fun _ _ => quotient_bias)

end
end ScalarChain

end
