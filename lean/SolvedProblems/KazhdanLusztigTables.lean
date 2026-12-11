module
public import SolvedProblems.KazhdanLusztigRootDivisor

/-! Polynomial functions on the full mask table. Splitting off the last
generator gives two prefix tables and the quadratic multiplication rule. -/
@[expose] public section
noncomputable section
namespace KLMasks.Stalk
open Submodule
open scoped Classical
variable {S W T : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (X₀ : S → T) {n : ℕ}
local notation "R" => MvPolynomial T ℝ
local notation "ρ" => rootPolynomial cs X₀

def tables (w : Fin n → S) : Submodule R (Mask n → R) :=
  span R (Set.range (monomial cs ρ w))

def prepend (b : Bool) (a : Mask n) : Mask (n+1) := Fin.cons b a

@[simp] theorem prepend_zero (b : Bool) (a : Mask n) : prepend b a 0 = b := by
  simp [prepend]

@[simp] theorem prepend_tail (b : Bool) (a : Mask n) : prepend b a ∘ Fin.succ = a := by
  funext i
  simp [prepend]

theorem prepend_self (a : Mask (n+1)) : prepend (a 0) (a ∘ Fin.succ) = a := by
  funext i
  cases i using Fin.cases <;> simp [prepend]

variable (v : Fin (n+1) → S)
local notation "w" => (v ∘ Fin.succ)

def lastRoot (f : Mask n) := ρ (endpoint cs w f) (v 0)

theorem endpoint_prepend (b : Bool) (a : Mask n) :
    endpoint cs v (prepend b a) = step cs (endpoint cs w a) (v 0) b := by
  rw [endpoint,prepend_tail,prepend_zero]

theorem code_prepend (b : Bool) (a : Mask n) :
    code cs v (prepend b a) = code cs w a +
      if down cs (endpoint cs w a) (v 0) then 2^n else 0 := by
  rw [code,lastDown,prepend_tail]

theorem table_split (F : Mask (n+1) → R) (hF : F ∈ tables cs X₀ v) :
    ∃ P ∈ tables cs X₀ w, ∃ Q ∈ tables cs X₀ w, ∀ b f,
      F (prepend b f) = P f + (if b then lastRoot cs X₀ v f else 0) * Q f := by
  unfold tables at hF
  induction hF using span_induction with
  | mem F h =>
    obtain ⟨D,rfl⟩ := h
    let A := monomial cs ρ w (D ∘ Fin.succ)
    have hA : A ∈ tables cs X₀ w := subset_span ⟨_,rfl⟩
    cases e : D 0
    · refine ⟨A,hA,0,zero_mem _,fun b f => ?_⟩
      simp [monomial,e,A]
    · refine ⟨0,zero_mem _,A,hA,fun b f => ?_⟩
      simp [monomial,e,A,lastRoot,mul_comm]
  | zero => exact ⟨0,zero_mem _,0,zero_mem _,by simp⟩
  | add F G _ _ ih jh =>
    obtain ⟨P,hP,Q,hQ,h⟩ := ih
    obtain ⟨A,hA,B,hB,k⟩ := jh
    refine ⟨P+A,add_mem hP hA,Q+B,add_mem hQ hB,fun b f => ?_⟩
    simp only [Pi.add_apply,h,k]
    ring
  | smul c F _ ih =>
    obtain ⟨P,hP,Q,hQ,h⟩ := ih
    refine ⟨c • P,smul_mem _ _ hP,c • Q,smul_mem _ _ hQ,fun b f => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,h]
    ring

theorem lift_piece (P : Mask n → R) (hP : P ∈ tables cs X₀ w) (take : Bool) :
    (fun f : Mask (n+1) => P (f ∘ Fin.succ) *
      (if take then (if f 0 then lastRoot cs X₀ v (f ∘ Fin.succ) else 0) else 1))
      ∈ tables cs X₀ v := by
  unfold tables at hP
  induction hP using span_induction with
  | mem F h =>
    obtain ⟨D,rfl⟩ := h
    exact subset_span ⟨Fin.cons take D,funext fun f => monomial_cons cs ρ v take D f⟩
  | zero => simp; exact zero_mem _
  | add F G _ _ ih jh =>
    simpa only [Pi.add_def,add_mul] using (tables cs X₀ v).add_mem ih jh
  | smul c F _ ih =>
    simpa only [Pi.smul_def,smul_eq_mul,mul_assoc] using (tables cs X₀ v).smul_mem c ih

theorem table_join (F : Mask (n+1) → R) {P Q : Mask n → R}
    (hP : P ∈ tables cs X₀ w) (hQ : Q ∈ tables cs X₀ w)
    (he : ∀ b f, F (prepend b f) = P f + (if b then lastRoot cs X₀ v f else 0) * Q f) :
    F ∈ tables cs X₀ v := by
  convert (tables cs X₀ v).add_mem (lift_piece cs X₀ v P hP false)
    (lift_piece cs X₀ v Q hQ true) using 1
  funext f
  simpa [mul_comm] using (congrArg F (prepend_self f).symm).trans (he (f 0) (f ∘ Fin.succ))

theorem empty_table (v : Fin 0 → S) (F : Mask 0 → R) : F ∈ tables cs X₀ v := by
  let a : Mask 0 := Fin.elim0
  have h : monomial cs ρ v a ∈ tables cs X₀ v := subset_span ⟨a,rfl⟩
  convert (tables cs X₀ v).smul_mem (F a) h using 1
  funext f
  rw [Subsingleton.elim f a]
  simp [monomial]

theorem table_const (v : Fin n → S) (c : R) :
    (fun _ => c) ∈ tables cs X₀ v := by
  induction n with
  | zero => exact empty_table cs X₀ _ _
  | succ n ih =>
    exact table_join cs X₀ v _ (ih _) (zero_mem _) (by simp)

theorem table_root (v : Fin n → S) (i : S) :
    (fun f => ρ (endpoint cs v f) i) ∈ tables cs X₀ v := by
  induction n with
  | zero => exact empty_table cs X₀ _ _
  | succ n ih =>
    let c : ℝ := 2 * Real.cos (Real.pi / M (v 0) i)
    refine table_join cs X₀ v _ (ih _) (table_const cs X₀ _ (MvPolynomial.C c)) ?_
    intro b f
    cases b <;> simp [endpoint_prepend,step,rootPolynomial_step,lastRoot,c,
      MvPolynomial.smul_eq_C_mul,mul_comm]

theorem table_mul (v : Fin n → S) {F G : Mask n → R}
    (hF : F ∈ tables cs X₀ v) (hG : G ∈ tables cs X₀ v) :
    (fun f => F f * G f) ∈ tables cs X₀ v := by
  induction n with
  | zero => exact empty_table cs X₀ _ _
  | succ n ih =>
    obtain ⟨P,hP,Q,hQ,h⟩ := table_split cs X₀ v F hF
    obtain ⟨A,hA,B,hB,k⟩ := table_split cs X₀ v G hG
    have hr : lastRoot cs X₀ v ∈ tables cs X₀ (v ∘ Fin.succ) := table_root cs X₀ _ _
    refine table_join cs X₀ v _ (ih _ hP hA)
      (add_mem (add_mem (ih _ hP hB) (ih _ hQ hA)) (ih _ hr (ih _ hQ hB))) ?_
    intro b f
    cases b <;> simp only [Pi.add_apply,h,k,ite_true,Bool.false_eq_true,ite_false] <;> ring

theorem table_adjusted (v : Fin n → S) (a : Mask n) :
    adjusted cs ρ v a ∈ tables cs X₀ v := by
  have h := expand_adjusted cs ρ v (tables cs X₀ v) a id (fun _ => 1) (by
    intro D _
    simp only [id_eq,mul_one]
    exact subset_span ⟨D,rfl⟩)
  simpa using h

theorem table_slice (F : Mask (n+1) → R) (hF : F ∈ tables cs X₀ v) (b : Bool) :
    (fun f => F (prepend b f)) ∈ tables cs X₀ w := by
  obtain ⟨P,hP,Q,hQ,he⟩ := table_split cs X₀ v F hF
  have hr : lastRoot cs X₀ v ∈ tables cs X₀ w := table_root cs X₀ _ _
  cases b
  · simpa [he] using hP
  · simp_rw [he,ite_true]
    exact add_mem hP (table_mul cs X₀ w hr hQ)

end KLMasks.Stalk
