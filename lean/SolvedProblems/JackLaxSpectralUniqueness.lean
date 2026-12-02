module
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace JackLaxUniqueness

/-- Row lengths are extended by zero after the last row. -/
def rowLength (p : List ℕ) (i : ℕ) : ℕ := p[i]?.getD 0
theorem row_antitone {p : List ℕ} (hp : p.Pairwise (·≥·)) : Antitone (rowLength p) := by
  induction p with
  | nil => intro i j _; simp [rowLength]
  | cons a p ih =>
    have h := List.pairwise_cons.mp hp
    intro i j ij
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j =>
        by_cases hj : j<p.length
        · simpa [rowLength,hj] using h.1 (p[j]) (List.getElem_mem hj)
        · simp [rowLength,not_lt.mp hj]
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ih h.2 (Nat.succ_le_succ_iff.mp ij)

/-- Content of the end of row i at the manuscript's specialization (α,−1). -/
def endContent (α : ℝ) (p : List ℕ) (i : ℕ) : ℝ := α * rowLength p i-i

theorem endContent_strict {α : ℝ} (hα : 0≤α) {p : List ℕ} (hp : p.Pairwise (·≥·)) :
    StrictAnti (endContent α p) := by
  intro i j ij
  have h : (rowLength p j:ℝ) ≤ (rowLength p i:ℝ) := by
    exact_mod_cast row_antitone hp ij.le
  have lt : (i:ℝ)<(j:ℝ) := by exact_mod_cast ij
  unfold endContent
  linarith [mul_le_mul_of_nonneg_left h hα]

section Linear
variable {I A K V W : Type*} [Field K] [Fintype I] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private theorem fixed_coordinates (shape : I→A) (c : I→K) (k : K)
    (unique : ∀ i j, shape i=shape j → c i=k → c j=k → i=j)
    (J : A→W) (indep : LinearIndependent K J) (x y : I→K)
    (hx : ∀ i, c i*x i=k*x i) (hy : ∀ i, c i*y i=k*y i)
    (norm : ∑ i, x i • J (shape i)=∑ i, y i • J (shape i)) : x=y := by
  classical
  let T := {i : I // c i=k}
  have sub : Function.Injective (fun i : T => shape i.val) := by
    intro i j eq; exact Subtype.ext (unique i j eq i.property j.property)
  have lin := indep.comp (fun i : T => shape i.val) sub
  have outside (v : I→K) (hv : ∀ i, c i*v i=k*v i) (i : I) (hi : c i≠k) : v i=0 :=
    (mul_eq_zero.mp (show (c i-k)*v i=0 by rw [sub_mul,hv i,sub_self])).resolve_left (sub_ne_zero.mpr hi)
  have sumT (v : I→K) (hv : ∀ i, c i*v i=k*v i) :
      (∑ i : T, v i.val • J (shape i.val))=∑ i, v i • J (shape i) := by
    have H := Fintype.sum_subtype_add_sum_subtype (fun i : I => c i=k) (fun i => v i • J (shape i))
    have zero : (∑ i : {i : I // ¬c i=k}, v i.val • J (shape i.val))=0 := by
      apply Finset.sum_eq_zero
      intro i _; rw [outside v hv i i.property,zero_smul]
    simpa only [zero,add_zero] using H
  have sum := (sumT x hx).trans (norm.trans (sumT y hy).symm)
  have eq := (Fintype.linearIndependent_iffₛ.mp lin) (fun i : T => x i) (fun i : T => y i) sum
  funext i
  by_cases hi : c i=k
  · exact eq ⟨i,hi⟩
  · rw [outside x hx i hi,outside y hy i hi]

/-- An eigenbasis may have repeated spectral values across diagrams. Its
constant-term map is still injective on each eigenspace if contents are
distinct within a diagram and the diagram-wise Jack constants are independent. -/
theorem normalized_eigenvectors (b : Module.Basis I K V) (shape : I→A) (c : I→K) (k : K)
    (unique : ∀ i j, shape i=shape j → c i=k → c j=k → i=j)
    (J : A→W) (indep : LinearIndependent K J) (L : V→ₗ[K] V) (C : V→ₗ[K] W)
    (diagonal : ∀ i, L (b i)=c i • b i) (constant : ∀ i, C (b i)=J (shape i))
    {x y : V} (hx : L x=k • x) (hy : L y=k • y) (hC : C x=C y) : x=y := by
  classical
  have coeff (z : V) (hz : L z=k • z) (i : I) : c i*b.repr z i=k*b.repr z i := by
    have H : (∑ j, (c j*b.repr z j) • b j)=(∑ j, (k*b.repr z j) • b j) := by
      calc
        _ = L (∑ j, b.repr z j • b j) := by simp only [map_sum,map_smul,diagonal,smul_smul,mul_comm]
        _ = k • (∑ j, b.repr z j • b j) := by rw [b.sum_repr,hz]
        _ = _ := by simp only [Finset.smul_sum,smul_smul]
    exact Fintype.linearIndependent_iffₛ.mp b.linearIndependent _ _ H i
  have cc (z : V) : ∑ j, b.repr z j • J (shape j)=C z := by
    calc
      _ = C (∑ j, b.repr z j • b j) := by simp only [map_sum,map_smul,constant]
      _ = C z := by rw [b.sum_repr]
  have H := fixed_coordinates shape c k unique J indep (b.repr x) (b.repr y) (coeff x hx) (coeff y hy)
    ((cc x).trans (hC.trans (cc y).symm))
  apply b.repr.injective
  ext i; exact congrFun H i

end Linear

/-- The spectral uniqueness argument with actual positive-parameter Jack
contents indexed by their decreasing row length lists. The basis and its
constant terms are explicit hypotheses from the cited eigenbasis theorem. -/
theorem jack_normalization_unique {I A V W : Type*} [Fintype I]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis I ℝ V) (shape : I→A) (parts : A→List ℕ) (row : I→ℕ)
    (sorted : ∀ i, (parts (shape i)).Pairwise (·≥·))
    (indexed : Function.Injective (fun i => (shape i,row i)))
    (α : ℝ) (hα : 0≤α) (k : ℝ) (J : A → W) (indep : LinearIndependent ℝ J)
    (L : V→ₗ[ℝ] V) (C : V→ₗ[ℝ] W)
    (diag : ∀ i, L (b i)=endContent α (parts (shape i)) (row i) • b i)
    (constant : ∀ i, C (b i)=J (shape i)) {x y : V}
    (hx : L x=k • x) (hy : L y=k • y) (hC : C x=C y) : x=y := by
  apply normalized_eigenvectors b shape _ k _ J indep L C diag constant hx hy hC
  intro i j e h₁ h₂
  rw [←e] at h₂
  apply indexed
  exact Prod.ext e ((endContent_strict hα (sorted i)).injective (h₁.trans h₂.symm))

end JackLaxUniqueness
