module
public import SolvedProblems.KazhdanLusztigDownsets
public import SolvedProblems.KazhdanLusztigRoots

/-! The down-step columns. Expand an adjusted column one factor at a
time. Every term is an unadjusted column in the same endpoint fiber,
by downward closure of its family of down-step sets. -/
@[expose] public section
noncomputable section
namespace KLMasks
open Rule Submodule Module
open scoped Classical
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {K : Type*} [CommRing K] (r : W → S → K)

def monomial : {n : ℕ} → (Fin n → S) → Mask n → Mask n → K
  | 0, _, _, _ => 1
  | _+1, w, D, f =>
    monomial (w ∘ Fin.succ) (D ∘ Fin.succ) (f ∘ Fin.succ) *
      if D 0 then
        if f 0 then r (endpoint cs (w ∘ Fin.succ) (f ∘ Fin.succ)) (w 0) else 0
      else 1

variable {n : ℕ} (w : Fin n → S)

theorem monomial_cons (v : Fin (n+1) → S) (b : Bool) (B : Mask n) (f : Mask (n+1)) :
    monomial cs r v (Fin.cons b B) f =
      monomial cs r (v ∘ Fin.succ) B (f ∘ Fin.succ) *
        if b then
          if f 0 then r (endpoint cs (v ∘ Fin.succ) (f ∘ Fin.succ)) (v 0) else 0
        else 1 := by
  have he : (Fin.cons (α := fun _ => Bool) b B) ∘ Fin.succ = B := by funext i; simp
  rw [monomial,he,Fin.cons_zero]

theorem monomial_bare (v : W → S → ℂ) (a f : Mask n) :
    monomial cs v w (descents cs w a) f = Paths.bare cs v w a f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [descents,monomial_cons,ih,Paths.bare]

/-- The row weights allow induction after peeling off the last factor.
The argument works before specialization over any commutative ring. -/
theorem expand_adjusted {ι : Type*} (P : Submodule K (ι → K))
    (a : Mask n) (row : ι → Mask n) (c : ι → K)
    (h : ∀ D : Mask n, (∀ i, D i = true → descents cs w a i = true) →
      (fun i => monomial cs r w D (row i) * c i) ∈ P) :
    (fun i => adjusted cs r w a (row i) * c i) ∈ P := by
  induction n generalizing c with
  | zero => exact h (fun _ => false) (fun i => Fin.elim0 i)
  | succ n ih =>
    let t := endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ)
    let y (i : ι) := endpoint cs (w ∘ Fin.succ) (row i ∘ Fin.succ)
    let z (i : ι) := factor cs r t (y i) (w 0) (a 0) (row i 0)
    have hp : (fun i => adjusted cs r (w ∘ Fin.succ) (a ∘ Fin.succ)
        (row i ∘ Fin.succ) * (z i * c i)) ∈ P := by
      apply ih (w ∘ Fin.succ) (a ∘ Fin.succ) (fun i => row i ∘ Fin.succ) (fun i => z i * c i)
      intro B hB
      have hc (b : Bool) (hb : b = true → down cs t (w 0) = true) :
          (fun i => monomial cs r w (Fin.cons b B) (row i) * c i) ∈ P := by
        apply h
        intro j
        rw [descents]
        cases j using Fin.cases with
        | zero => simpa [lastDown,t] using hb
        | succ j => simpa using hB j
      have h₀ := hc false (by simp)
      by_cases hd : down cs t (w 0) = true
      · have h₁ := hc true (fun _ => hd)
        let k := if a 0 then 0 else r (t * cs.simple (w 0)) (w 0)
        convert P.sub_mem h₁ (P.smul_mem k h₀) using 1
        funext i
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,monomial_cons,ite_true,
          Bool.false_eq_true,ite_false,z,factor,hd,k,y]
        ring
      · simpa only [monomial_cons,Bool.false_eq_true,ite_false,mul_one,z,factor,hd,one_mul]
          using h₀
    simpa only [adjusted,mul_assoc,z,t,y] using hp

variable (u : W)

/-- No Hilbert series or freeness theorem is needed for this inclusion. -/
theorem adjusted_le_monomial :
    span K (Set.range (fun a f : Fiber cs w u => adjusted cs r w a f)) ≤
      span K (Set.range (fun a f : Fiber cs w u => monomial cs r w (descents cs w a) f)) := by
  refine span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  let P := span K (Set.range (fun a f : Fiber cs w u => monomial cs r w (descents cs w a) f))
  have he (D : Mask n) (hD : ∀ i, D i = true → descents cs w a i = true) :
      (fun f : Fiber cs w u => monomial cs r w D f * 1) ∈ P := by
    obtain ⟨b,hb,hd⟩ := lower_descents cs w a D _ (cs.bruhatLE_refl _) hD
    simp only [mul_one,← hd]
    exact subset_span ⟨⟨b,hb.trans a.property⟩,rfl⟩
  change (fun f : Fiber cs w u => adjusted cs r w a f) ∈ P
  simpa only [mul_one] using expand_adjusted cs r w P a (fun f => f.val) (fun _ => 1) he

variable [IsDomain K]

theorem monomial_independent (hr : ∀ x s, r x s ≠ 0) :
    LinearIndependent K
      (fun a f : Fiber cs w u => monomial cs r w (descents cs w a) f) := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  apply le_antisymm _ (finrank_range_le_card _)
  have : Module.Finite K (span K (Set.range
      (fun a f : Fiber cs w u => monomial cs r w (descents cs w a) f))) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  exact (finrank_span_eq_card (adjusted_independent cs r hr w u)).symm.le.trans
    (Submodule.finrank_mono (adjusted_le_monomial cs r w u))

/-- Independence of the unadjusted path columns actually used in the
matching rule, specialized at all simple roots equal to one. -/
theorem family_independent :
    LinearIndependent ℂ (fun a f : Fiber cs w u =>
      Paths.weight (Paths.families cs (labels w (M := M)) w a f)) := by
  simp_rw [family_root cs w w (fun i => ⟨i,rfl⟩),← monomial_bare]
  exact monomial_independent cs _ w u (rootValue_ne cs)

end KLMasks
