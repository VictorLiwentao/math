import DMM.Obstruction

/-! Extracting a scalar correspondence from a CM-equivariant homomorphism.
One common CM direction suffices. The real structure needed here is that
each of the four elliptic entries commutes with multiplication by i and
that a nonzero entry is surjective. -/
namespace DMM
open Function
noncomputable section
variable {E : Type*} [AddCommGroup E]

def CmEntry (J f : E →+ E) := Function.Commute f J ∧ (f = 0 ∨ Surjective f)

lemma comm_pair {J α β f : E →+ E}
    (a : ∀ x, α x = x+x+J x) (b : ∀ x, β x = x+x-J x)
    (h : Function.Commute f J) : Function.Commute f α ∧ Function.Commute f β := by
  constructor <;> intro x
  · rw [a,a,map_add,map_add,h x]
  · rw [b,b,map_sub,map_add,h x]

lemma cm_unequal {J α β : E →+ E} (j2 : ∀ x, J (J x) = -x)
    (a : ∀ x, α x = x+x+J x) (b : ∀ x, β x = x+x-J x)
    (pt : ∃ z, z ≠ 0 ∧ α z = 0) {m : ℕ} (hm : 0 < m) :
    α^[m] ≠ β^[m] := by
  obtain ⟨z,hz,ha,hb,_⟩ := cm_kernel_point J α β j2 a b pt
  have nz (k : ℕ) : β^[k] z ≠ 0 := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      rw [iterate_succ_apply,hb]
      have flip (j : ℕ) : β^[j] (-z) = -(β^[j] z) := by
        induction j with
        | zero => rfl
        | succ j ih => rw [iterate_succ_apply',ih,map_neg,iterate_succ_apply']
      rw [flip]
      exact neg_ne_zero.mpr ih
  intro eq
  apply nz m
  rw [← eq]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [iterate_succ_apply,ha,iterate_zero]

lemma cross_zero {γ δ : E →+ E} {m : ℕ} (diff : γ^[m] ≠ δ^[m])
    {f : E →+ E} (hf : f = 0 ∨ Surjective f)
    (comm : Function.Commute f γ)
    (swap : ∀ x, f (γ^[m] x) = δ^[m] (f x)) : f = 0 := by
  rcases hf with h|h
  · exact h
  · apply False.elim
    apply diff
    funext y
    obtain ⟨x,rfl⟩ := h y
    exact (comm.iterate_right m x).symm.trans (swap x)

def col₁ (ψ : E × E →+ E × E) : E →+ E × E := ψ.comp (AddMonoidHom.inl E E)
def col₂ (ψ : E × E →+ E × E) : E →+ E × E := ψ.comp (AddMonoidHom.inr E E)
def diagDir (α β : E →+ E) (j : ℕ) (x : E) := (α^[j] x, β^[j] x)

theorem scalar_extraction {J α β : E →+ E} (j2 : ∀ x, J (J x) = -x)
    (a : ∀ x, α x = x+x+J x) (b : ∀ x, β x = x+x-J x)
    (pt : ∃ z, z ≠ 0 ∧ α z = 0) (sa : Surjective α) (sb : Surjective β)
    {m : ℕ} (hm : 0 < m) (ψ : E × E →+ E × E)
    (h₁₁ : CmEntry J ((AddMonoidHom.fst E E).comp (col₁ ψ)))
    (h₂₁ : CmEntry J ((AddMonoidHom.snd E E).comp (col₁ ψ)))
    (h₁₂ : CmEntry J ((AddMonoidHom.fst E E).comp (col₂ ψ)))
    (h₂₂ : CmEntry J ((AddMonoidHom.snd E E).comp (col₂ ψ)))
    (comm : Function.Commute ψ ((torus α β)^[m])) (j : ℕ)
    (direction : ∀ x : E, ∃ y, ψ (diagDir α β j x) = diagDir α β j y) :
    ∃ L : E →+ E, Function.Commute L α ∧ Function.Commute L β ∧
      (L = 0 ∨ Surjective L) ∧ ψ = torus L L := by
  have diff := cm_unequal j2 a b pt hm
  have z₁ := cross_zero diff h₂₁.2 (comm_pair a b h₂₁.1).1 (by
    intro x
    have e := comm (x,0)
    rw [torus_iterate,iterate_zero] at e
    have he := congrArg Prod.snd e
    rw [show ψ (x,0) = ((ψ (x,0)).1,(ψ (x,0)).2) from rfl,torus_iterate] at he
    exact he)
  have z₂ := cross_zero diff.symm h₁₂.2 (comm_pair a b h₁₂.1).2 (by
    intro x
    have e := comm (0,x)
    rw [torus_iterate,iterate_zero] at e
    have he := congrArg Prod.fst e
    rw [show ψ (0,x) = ((ψ (0,x)).1,(ψ (0,x)).2) from rfl,torus_iterate] at he
    exact he)
  let L := (AddMonoidHom.fst E E).comp (col₁ ψ)
  let R := (AddMonoidHom.snd E E).comp (col₂ ψ)
  have coord (x y : E) : ψ (x,y) = (L x,R y) := by
    have x₀ : (ψ (x,0)).2 = 0 := DFunLike.congr_fun z₁ x
    have y₀ : (ψ (0,y)).1 = 0 := DFunLike.congr_fun z₂ y
    rw [show (x,y) = (x,0) + (0,y) by simp,map_add]
    exact Prod.ext (by change (ψ (x,0)).1 + (ψ (0,y)).1 = L x; rw [y₀,add_zero]; rfl)
      (by change (ψ (x,0)).2 + (ψ (0,y)).2 = R y; rw [x₀,zero_add]; rfl)
  obtain ⟨la,lb⟩ := comm_pair a b h₁₁.1
  obtain ⟨ra,rb⟩ := comm_pair a b h₂₂.1
  have ab : Function.Commute α β := by
    intro x
    rw [a (β x),b (α x),b,a,map_sub,map_add,map_add,map_add]
    abel
  have eq : L = R := by
    ext z
    obtain ⟨x,rfl⟩ := ((sb.iterate j).comp (sa.iterate j)) z
    obtain ⟨y,e⟩ := direction x
    simp only [diagDir,coord,Prod.mk.injEq] at e
    change L (β^[j] (α^[j] x)) = R (β^[j] (α^[j] x))
    change Function.Commute L β at lb
    change Function.Commute R α at ra
    rw [lb.iterate_right j,e.1,(ab.iterate_left j).iterate_right j x |>.symm,
      ra.iterate_right j,e.2]
    exact ((ab.iterate_left j).iterate_right j y).symm
  refine ⟨L,la,lb,h₁₁.2,?_⟩
  ext ⟨x,y⟩ <;> rw [coord,← eq] <;> rfl
end
end DMM
