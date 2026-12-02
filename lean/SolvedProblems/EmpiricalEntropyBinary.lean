module

public import SolvedProblems.EmpiricalEntropyFibers
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Finset

theorem no_collision {I N : ℕ} (inj : Set.InjOn (observed N) (unordered I N)) : ambiguous I N=∅ := by
  classical
  apply eq_empty_of_forall_notMem
  intro T h
  obtain ⟨t,U,u,ne,e⟩ := mem_filter.mp h
  exact ne (inj u t e)

theorem unary (N : ℕ) (hn : 0<N) : fixedCount 1 N=1 ∧ ambiguous 1 N=∅ := by
  classical
  have s : unordered 1 N={{N}} := by
    ext T
    rw [mem_unordered,mem_singleton]
    constructor
    · rintro ⟨card,sum,_⟩
      obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp card
      simp_all
    · rintro rfl; simp [hn]
  have inj : Set.InjOn (observed N) (unordered 1 N) := by rw [s]; simp
  exact ⟨by simp [fixedCount,fixedSpectrum,s],no_collision inj⟩

def binaryParts (N a : ℕ) : Multiset ℕ := {a,N-a}

theorem binary_range (N : ℕ) : unordered 2 N=(Icc 1 (N/2)).image (binaryParts N) := by
  classical
  ext T
  rw [mem_unordered,mem_image]
  constructor
  · rintro ⟨card,sum,pos⟩
    obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp card
    have eq : a+b=N := by simpa using sum
    have pa := pos a (by simp)
    have pb := pos b (by simp)
    by_cases le : a≤b
    · exact ⟨a,mem_Icc.mpr ⟨pa,by omega⟩,by simp [binaryParts,show N-a=b by omega]⟩
    · exact ⟨b,mem_Icc.mpr ⟨pb,by omega⟩,by rw [binaryParts,show N-b=a by omega,Multiset.pair_comm]⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨pa,cap⟩ := mem_Icc.mp h
    have pb : 0<N-a := by omega
    simp [binaryParts,show 0<a by omega,pb,show a+(N-a)=N by omega]

theorem binary_formula (N a : ℕ) (hn : 0<N) (ha : a≤N) :
    observed N (binaryParts N a)=Real.binEntropy ((a:ℝ)/N) := by
  have n0 : (N:ℝ)≠0 := by exact_mod_cast hn.ne'
  have eq : ((N-a:ℕ):ℝ)/N=1-(a:ℝ)/N := by rw [Nat.cast_sub ha]; field_simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog_def]
  change (Multiset.map (fun t : ℕ => -((t:ℝ)/N)*Real.log ((t:ℝ)/N))
    (a::ₘ(N-a)::ₘ0)).sum = _
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,add_zero,eq]

theorem binary (N : ℕ) (hn : 0<N) : fixedCount 2 N=N/2 ∧ ambiguous 2 N=∅ := by
  classical
  let S := Icc 1 (N/2)
  have interval (a : ℕ) (h : a∈S) : (a:ℝ)/N∈Set.Icc (0:ℝ) 2⁻¹ := by
    have cap : 2*a≤N := by have := (mem_Icc.mp h).2; omega
    have nr : 0<(N:ℝ) := by exact_mod_cast hn
    refine ⟨by positivity,(div_le_iff₀ nr).2 ?_⟩
    have realCap : 2*(a:ℝ)≤N := by exact_mod_cast cap
    linarith
  have distinct : Set.InjOn (observed N ∘ binaryParts N) S := by
    intro a ha b hb eq
    change observed N (binaryParts N a)=observed N (binaryParts N b) at eq
    have p {i : ℕ} (h : i∈S) : i≤N := (mem_Icc.mp h).2.trans (Nat.div_le_self _ _)
    rw [binary_formula N a hn (p ha),binary_formula N b hn (p hb)] at eq
    have e := Real.binEntropy_strictMonoOn.injOn (interval a ha) (interval b hb) eq
    exact_mod_cast (div_left_inj' (show (N:ℝ)≠0 by exact_mod_cast hn.ne')).mp e
  have inj : Set.InjOn (observed N) (unordered 2 N) := by
    intro T ht U hu e
    change T∈unordered 2 N at ht
    change U∈unordered 2 N at hu
    rw [binary_range] at ht hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    exact congrArg (binaryParts N) (distinct ha hb e)
  refine ⟨?_,no_collision inj⟩
  unfold fixedCount fixedSpectrum
  rw [binary_range,Finset.image_image,card_image_of_injOn distinct]
  simp [S]

end EmpiricalEntropy
