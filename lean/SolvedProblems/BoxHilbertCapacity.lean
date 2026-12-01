module
public import SolvedProblems.DistanceEnergyMagnitude
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
@[expose] public section
noncomputable section
namespace BoxFourier
open Set Finset Submodule
open scoped InnerProductSpace Topology
variable {X H : Type*} [PseudoMetricSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def interpolate (φ : X→H) (S : Set X) (v : H) := ∀ x∈S,⟪v,φ x⟫_ℝ=1
def finiteField {n : ℕ} (φ : X→H) (p : Fin n→X) (a : Fin n→ℝ) := ∑ i,a i • φ (p i)
theorem feature_energy (φ : X→H) (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) {n : ℕ}
    (p : Fin n→X) (a : Fin n→ℝ) :
    FirstMagnitude.energy (fun i j => Real.exp (-(1*dist (p i) (p j)))) a=‖finiteField φ p a‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [finiteField,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,K,FirstMagnitude.energy,one_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [dist_comm (p j) (p i)];ring
theorem eval_field {φ : X→H} {S : Set X} {v : H} (hi : interpolate φ S v)
    {n : ℕ} {p : Fin n→X} (hp : ∀ i,p i∈S) (a : Fin n→ℝ) :
    ⟪v,finiteField φ p a⟫_ℝ=∑ i,a i := by
  simp [finiteField,inner_sum,real_inner_smul_right,fun i => hi _ (hp i)]
theorem ratio_upper {φ : X→H} (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) {S : Set X} {v : H}
    (hi : interpolate φ S v) {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : r≤‖v‖^2 := by
  rcases hr with rfl|⟨n,p,a,hp,hs,he,rfl⟩
  · positivity
  rw [feature_energy φ K] at he ⊢
  apply (inv_le_iff_one_le_mul₀ he).mpr
  have h := real_inner_le_norm v (finiteField φ p a)
  rw [eval_field hi hp a,hs] at h
  nlinarith [mul_self_le_mul_self zero_le_one h]

theorem field_span {φ : X→H} {S : Set X} {q : H}
    (hq : q∈Submodule.span ℝ (Set.range (fun x : S => φ x))) :
    ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ), (∀ i,p i∈S) ∧ finiteField φ p a=q := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
  let e := (Fintype.equivFin c.support).symm
  refine ⟨Fintype.card c.support,fun i => ((e i).val:S).val,fun i => c (e i).val,
    fun i => (e i).val.property,?_⟩
  unfold finiteField
  rw [←hc,Finsupp.sum]
  exact (e.sum_comp (fun j : c.support => c j.val • φ (j.val : X))).trans (by simpa only [Finset.attach_eq_univ] using Finset.sum_attach c.support (fun j : S => c j • φ j))

theorem magnitude_minimizer [CompleteSpace H] {S : Set X} (φ : X→H)
    (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) (nonempty : ∃ v,interpolate φ S v) :
    ∃ v : H,interpolate φ S v ∧ FirstMagnitude.magnitude S 1=‖v‖^2 ∧
      ∀ u : H,interpolate φ S u → ‖v‖^2≤‖u‖^2 := by
  classical
  obtain ⟨u,iu⟩ := nonempty
  let P := Submodule.span ℝ (Set.range (fun x : S => φ x))
  let W := P.topologicalClosure
  have : CompleteSpace W := P.isClosed_topologicalClosure.completeSpace_coe
  let v := W.starProjection u
  have hproj := W.sub_starProjection_mem_orthogonal u
  have hv : interpolate φ S v := by
    intro x hx
    have mp : φ x∈P := Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
    have h := hproj _ (P.le_topologicalClosure mp)
    rw [inner_sub_right] at h
    have a := iu x hx
    have e₁ := real_inner_comm (φ x) u
    have e₂ := real_inner_comm (φ x) v
    change ⟪φ x,u⟫_ℝ-⟪φ x,v⟫_ℝ=0 at h
    linarith
  have bnd : BddAbove (FirstMagnitude.ratios S 1) := ⟨_,fun _ h => ratio_upper K iu h⟩
  let M := FirstMagnitude.magnitude S 1
  have Mnn : 0≤M := le_csSup bnd (Or.inl rfl : (0:ℝ)∈FirstMagnitude.ratios S 1)
  have allField {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hp : ∀ i,p i∈S) :
      ⟪v,finiteField φ p a⟫_ℝ^2≤M*‖finiteField φ p a‖^2 := by
    let A := ∑ i,a i
    rw [eval_field hv hp]
    change A^2≤_
    by_cases az : A=0
    · rw [az,zero_pow (by decide : 2≠0)];exact mul_nonneg Mnn (sq_nonneg _)
    let f := finiteField φ p a
    have ne : f≠0 := by intro eq; apply az;change (∑ i,a i)=0;rw [←eval_field hv hp,show finiteField φ p a=0 from eq,inner_zero_right]
    let c := fun i => A⁻¹*a i
    have cn : ∑ i,c i=1 := by rw [show (∑ i,c i)=A⁻¹*A from (Finset.mul_sum ..).symm,inv_mul_cancel₀ az]
    have scale : finiteField φ p c=A⁻¹ • f := by
      simp only [c,f,finiteField,Finset.smul_sum,smul_smul]
    have en : FirstMagnitude.energy (fun i j => Real.exp (-(1*dist (p i) (p j)))) c =
        ‖f‖^2/A^2 := by
      rw [feature_energy φ K,scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow];ring
    have pos : 0<‖f‖^2/A^2 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr ne)) (sq_pos_of_ne_zero az)
    have test : (‖f‖^2/A^2)⁻¹∈FirstMagnitude.ratios S 1 := Or.inr ⟨n,p,c,hp,cn,en.trans_gt pos,congrArg Inv.inv en.symm⟩
    have le := le_csSup bnd test
    change _≤M at le
    rw [inv_div,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr ne))] at le
    exact le
  have D : IsClosed {q : H | ⟪v,q⟫_ℝ^2≤M*‖q‖^2} := isClosed_le (by fun_prop) (by fun_prop)
  have inc : (P:Set H) ⊆ {q : H | ⟪v,q⟫_ℝ^2≤M*‖q‖^2} := by
    intro q hq;obtain ⟨n,p,a,hp,eq⟩ := field_span hq
    rw [←eq];exact allField p a hp
  have main := (closure_minimal inc D) (show v∈closure (P:Set H) from W.starProjection_apply_mem u)
  change ⟪v,v⟫_ℝ^2≤M*‖v‖^2 at main
  rw [real_inner_self_eq_norm_sq] at main
  have lower : ‖v‖^2≤M := by nlinarith [sq_nonneg (‖v‖^2-M)]
  have upper (z : H) (hz : interpolate φ S z) : M≤‖z‖^2 :=
    csSup_le ⟨0,Or.inl rfl⟩ (fun _ h => ratio_upper K hz h)
  exact ⟨v,hv,le_antisymm (upper v hv) lower,fun z hz => lower.trans (upper z hz)⟩
end BoxFourier
