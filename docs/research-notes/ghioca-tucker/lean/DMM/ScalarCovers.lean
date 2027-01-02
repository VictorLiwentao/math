import DMM.ScalarExtraction
import DMM.ObstructionDominance

/-! Building two scalar covers out of a finite correspondence. The
CM input is only made for the entries of actual period homomorphisms.
The kernel of return powers must have dense union. -/
noncomputable section
namespace DMM
open Function Set
variable {E : Type*} [AddCommGroup E]

lemma nsmul_iterate (a : E →+ E) (j N : ℕ) (x : E) : a^[j] (N • x) = N • a^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih,map_nsmul,iterate_succ_apply']

lemma sub_iterate (a : E →+ E) (j : ℕ) (x y : E) : a^[j] (x-y) = a^[j] x - a^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih,map_sub,iterate_succ_apply',iterate_succ_apply' _ _ y]

lemma direction_of_pairs {V : Set ((E × E) × (E × E))} {α β : E →+ E}
    {N : ℕ} {ψ : E × E →+ E × E}
    (slope : ∀ x y x' y', (x,y) ∈ V → (x',y') ∈ V → ψ (x-x') = N • (y-y'))
    (j : ℕ) (pair : ∀ x, ∃ y, (diagDir α β j x,diagDir α β j y) ∈ V) :
    ∀ x, ∃ y, ψ (diagDir α β j x) = diagDir α β j y := by
  intro x
  obtain ⟨y,hy⟩ := pair x
  obtain ⟨z,hz⟩ := pair 0
  have e := slope _ _ _ _ hy hz
  rw [show diagDir α β j 0 = (0:E × E) by
    rw [diagDir,iterate_zero,iterate_zero]; rfl,sub_zero] at e
  refine ⟨N • (y-z),?_⟩
  rw [e]
  simp [diagDir]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [CompactSpace E] [T2Space E]

def CmPeriods (J : E →+ E) (V : Set ((E × E) × (E × E))) :=
  ∀ N : ℕ, 0 < N → ∀ ψ : E × E →+ E × E, Continuous ψ →
    (∀ x, (N • x,ψ x) ∈ periods V) →
      CmEntry J ((AddMonoidHom.fst E E).comp (col₁ ψ)) ∧
      CmEntry J ((AddMonoidHom.snd E E).comp (col₁ ψ)) ∧
      CmEntry J ((AddMonoidHom.fst E E).comp (col₂ ψ)) ∧
      CmEntry J ((AddMonoidHom.snd E E).comp (col₂ ψ))

theorem extract_covers {J α β : E →+ E} (j2 : ∀ x, J (J x) = -x)
    (a : ∀ x, α x = x+x+J x) (b : ∀ x, β x = x+x-J x)
    (pt : ∃ z, z ≠ 0 ∧ α z = 0) (sa : Surjective α) (sb : Surjective β)
    {m M : ℕ} (hm : 0 < m) {A : E × E →+ E × E} (ha : ⇑A = (torus α β)^[m])
    {V : Set ((E × E) × (E × E))}
    (D : FiniteCorrespondence V A M)
    (other : ∀ y, ∃ x, (x,y) ∈ V)
    (finite : ∀ n : ℕ, {y | A^[n] y = 0}.Finite)
    (dense : Dense {x | ∃ n : ℕ, A^[n] x = 0})
    (div : ∀ n : ℕ, 0 < n → Surjective (fun x : E => n • x))
    (cm : CmPeriods J V)
    (j : ℕ) (pair : ∀ x, ∃ y, (diagDir α β j x,diagDir α β j y) ∈ V) :
    ∃ (N : ℕ) (u v : ScalarCover α β) (r : ℕ), 0 < N ∧ 0 < r ∧
      (∀ x, u.lin x = N • x) ∧ u.shift = 0 ∧ (torus α β)^[m*r] v.shift = v.shift ∧
      Continuous v.lin ∧ ∀ x, (coverMap u x,coverMap v x) ∈ V := by
  have div2 (n : ℕ) (hn : 0 < n) : Surjective (fun x : E × E => n • x) := by
    rintro ⟨x,y⟩
    obtain ⟨w,hw⟩ := div n hn x
    obtain ⟨z,hz⟩ := div n hn y
    exact ⟨(w,z),Prod.ext hw hz⟩
  obtain ⟨N,hN,ψ,cts,comm,per,slope⟩ := correspondence_linear D finite dense
    (div2 _ (Nat.factorial_pos M))
  obtain ⟨e,f,g,h⟩ := cm N hN ψ cts per
  rw [ha] at comm
  obtain ⟨L,ca,cb,_,eq⟩ := scalar_extraction j2 a b pt sa sb hm ψ e f g h comm j
    (direction_of_pairs slope j pair)
  obtain ⟨y,hy,r,hr,fix⟩ := periodic_zero_fiber D
  have sur : Surjective L := by
    intro x
    obtain ⟨v,hv⟩ := div2 N hN (x,0)
    obtain ⟨w,hw⟩ := other (v+y)
    have e := slope w _ 0 y hw hy
    change N • v = (x,0) at hv
    rw [add_sub_cancel_right,hv,eq] at e
    exact ⟨_,congrArg Prod.fst e⟩
  let u : ScalarCover α β :=
    ⟨nsmulAddMonoidHom (α := E) N,div N hN,fun x => (map_nsmul α N x).symm,
      fun x => (map_nsmul β N x).symm,0⟩
  let v : ScalarCover α β := ⟨L,sur,ca,cb,y⟩
  refine ⟨N,u,v,r,hN,hr,fun _ => rfl,rfl,?_,?_,?_⟩
  · rw [iterate_mul,← ha]
    exact fix
  · have c : Continuous (fun x : E => ψ (x,0)) := cts.comp (continuous_id.prodMk continuous_const)
    rw [eq] at c
    exact c.fst
  · intro x
    have hit := (per x _).mp hy
    rw [eq,Prod.mk_add_mk,zero_add,add_comm y] at hit
    rw [coverMap,show u.shift = 0 from rfl,add_zero]
    exact hit
end DMM
