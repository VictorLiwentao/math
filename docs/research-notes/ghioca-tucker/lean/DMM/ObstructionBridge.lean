import DMM.NormalTransfer
import DMM.ObstructionProjective

/-! Apply the projective vanishing relation to both projections of a
scalar correspondence. No irreducibility assumption is needed for the
residual zero sets; their only required property is sparsity. -/

namespace DMM
open Function MvPolynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {t : K} {g : P3 K → P3 K}
  {n : ℕ} {k : Four K}

lemma projective_transfer (ht : BaseFree t) (G : ProjectiveLift g)
    (hk : SemiInvariant k) (tr : NormalTransfer n t G.map k) :
    ∃ r : Four K, ¬ q (indets K) ∣ r ∧ SemiInvariant r ∧ ∀ p : P3 K,
      ((∃ i < n, octicVanishing t ((projectiveMap t ht)^[i] p)) ∨
        projectiveVanishing r ((projectiveMap t ht)^[n] p)) ↔
      (projectiveVanishing r p ∨ projectiveVanishing k (g p)) := by
  obtain ⟨r,hr,sr,eq⟩ := tr
  refine ⟨r,hr,sr,fun p => ?_⟩
  rw [← projective_normal_zero ht,← projective_factor_zero G hk,
    ← projective_factor_zero (iterLift (qLift ht) n) sr]
  exact eq p.rep

variable {E : Type*} [AddCommGroup E] {α β : E →+ E} {m : ℕ}
  {u v : ScalarCover α β} {C : Set (E × E)} {a b : ℕ}

def SparseUnder (d : AxisModel u v C m) (ψ : E × E → P3 K) : Prop :=
  ∀ r : Four K, ¬ q (indets K) ∣ r → SemiInvariant r →
    Sparse d {z | projectiveVanishing r (ψ z)}

/-- The residual geometric input for a particular pair of powers.
All equations in the common target and all cancellation are outside
this definition. The period m can be any positive multiple of n. -/
structure ScalarCorrespondence (ht : BaseFree t) (g : P3 K → P3 K) (n a b : ℕ)
    (d : AxisModel u v C m) (η : E × E → P3 K) : Prop where
  divides : n ∣ m
  torusMap : Semiconj η (torus α β) (projectiveMap t ht)
  octic : ∀ z, z ∈ C ↔ octicVanishing t (η z)
  matching : ∀ z, g^[a] (η (coverMap u z)) = g^[b] (η (coverMap v z))
  sparseU : SparseUnder d (η ∘ coverMap u)
  sparseV : SparseUnder d (η ∘ coverMap v)

theorem axis_transfer_contradiction {ht : BaseFree t} (G : ProjectiveLift g)
    {d : AxisModel u v C m} {η : E × E → P3 K}
    (D : ScalarCorrespondence ht g n a b d η) (hk : SemiInvariant k)
    (ta : NormalTransfer m t (G.map^[a]) k) (tb : NormalTransfer m t (G.map^[b]) k) :
    False := by
  obtain ⟨r,hr,sr,ea⟩ := projective_transfer ht (iterLift G a) hk ta
  obtain ⟨s,hs,ss,eb⟩ := projective_transfer ht (iterLift G b) hk tb
  apply sparse_contradiction d _ _ {z | projectiveVanishing k (g^[a] (η (coverMap u z)))}
    (D.sparseU _ hr sr) (D.sparseV _ hs ss)
  · intro z hz
    apply (ea (η (coverMap u z))).mp
    rcases hz with h|h
    · exact Or.inl ⟨0,d.positive,(D.octic _).mp h⟩
    · right
      rw [← D.torusMap.iterate_right m,torus_fixed_shift u z d.ufix]
      exact h
  · intro z hz
    have e := (eb (η (coverMap v z))).mpr
    rw [← D.matching z] at e
    rcases e hz.symm with h|h
    · obtain ⟨i,hi,he⟩ := h
      rw [← D.torusMap.iterate_right i] at he
      exact Or.inl ⟨i,hi,(D.octic _).mpr he⟩
    · rw [← D.torusMap.iterate_right m,torus_fixed_shift v z d.vfix] at h
      exact Or.inr h

theorem no_collision_of_correspondence {t : ℂ} {ht : BaseFree t} {g : P3 ℂ → P3 ℂ}
    {G : ProjectiveLift g} {l : ℕ} (hl : 0 < l) (hG : PresentedByForms G l)
    {d : AxisModel u v C m} {η : E × E → P3 ℂ}
    (D : ScalarCorrespondence ht g n a b d η)
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g) :
    g^[a] '' locus (onCurve t) ≠ g^[b] '' locus (onCurve t) := by
  intro hit
  obtain ⟨j,hj⟩ := D.divides
  have hcomm : Function.Commute ((projectiveMap t ht)^[m]) g := by
    rw [hj,iterate_mul]
    exact comm.iterate_left j
  obtain ⟨k,hk,ta,tb⟩ := collision_transfers ht hl hG d.positive hcomm hit
  exact axis_transfer_contradiction G D hk ta tb

end
end DMM
