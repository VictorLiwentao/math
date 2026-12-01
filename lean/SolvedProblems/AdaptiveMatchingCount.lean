module

public import SolvedProblems.ResistanceMatchingOracle

@[expose] public section
noncomputable section
namespace ResistanceQuery
open Finset
variable {m : ℕ}
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

def Coherent (U : Finset (Perm m)) (D : Finset (Fin m)) : Prop :=
  ∀σ∈U,∀τ∈U,∀i∈D,σ i=τ i

theorem coherent_card {U : Finset (Perm m)} {D : Finset (Fin m)} (H : Coherent U D) :
    U.card≤(m-D.card).factorial := by
  classical
  rcases U.eq_empty_or_nonempty with rfl|⟨τ,hτ⟩
  · simp
  let f (σ : Perm m):=σ.trans τ.symm
  have inj : Function.Injective f:=by intro σ ρ eq;apply Equiv.ext;intro i;apply τ.symm.injective;exact congrArg (fun a : Perm m=>a i) eq
  have inc : U.image f⊆permsOfFinset (univ\D) := by
    intro v hv;obtain ⟨σ,hσ,rfl⟩:=mem_image.mp hv
    apply mem_perms_of_finset_iff.mpr
    intro i ne;simp only [mem_sdiff,mem_univ,true_and];intro hi
    apply ne;change τ.symm (σ i)=i;rw [H σ hσ τ hτ i hi,τ.symm_apply_apply]
  have b:=card_le_card inc
  simpa [Finset.card_image_of_injective _ inj,card_perms_of_finset,card_sdiff_of_subset (subset_univ D)] using b

def tails {q : ℕ} (A : Strategy (Request m) q) (U : Finset (Perm m)) (D : Finset (Fin m)) (k : ℕ) :=
  U.filter fun σ=>D.card+k≤(discoveries σ A D).card

theorem tails_bound {q : ℕ} (A : Strategy (Request m) q) (U : Finset (Perm m)) (D : Finset (Fin m))
    (h : Coherent U D) (k : ℕ) (fit : D.card+k≤m) :
    (tails A U D k).card ≤ q.choose k*(m-D.card-k).factorial := by
  classical
  induction A generalizing U D k with
  | done b=>
    cases k with
    | zero=>simpa [tails,discoveries] using coherent_card h
    | succ k=>simp [tails,discoveries]
  | @ask q x next ih=>
    cases k with
    | zero=>
      exact (card_le_card (filter_subset ..)).trans (by simpa using coherent_card h)
    | succ k=>
      have old : q.choose (k+1)≤(q+1).choose (k+1):=by rw [Nat.choose_succ_succ];exact Nat.le_add_left ..
      have pass (v : ℝ) (eq : ∀σ∈U,discoveries σ (.ask x next) D=discoveries σ (next v) D) :
          (tails (.ask x next) U D (k+1)).card≤(q+1).choose (k+1)*(m-D.card-(k+1)).factorial := by
        have same : tails (.ask x next) U D (k+1)=tails (next v) U D (k+1):=filter_congr fun σ hσ=>by rw [eq σ hσ]
        rw [same];exact (ih v U D h (k+1) fit).trans (Nat.mul_le_mul_right _ old)
      cases e:ticket x with
      | none=>exact pass (miss x) (fun _ _=>by simp [discoveries,e])
      | some pair=>
        obtain ⟨i,j⟩:=pair
        by_cases known:i∈D
        · rcases U.eq_empty_or_nonempty with rfl|⟨τ,hτ⟩
          · simp [tails]
          by_cases yes:τ i=j
          · exact pass (1/2) (fun σ hσ=>by simp [discoveries,e,(h σ hσ τ hτ i known).trans yes,insert_eq_of_mem known])
          · exact pass (miss x) (fun σ hσ=>by simp [discoveries,e,show σ i≠j from fun z=>yes ((h σ hσ τ hτ i known).symm.trans z)])
        · let Y:=U.filter fun σ=>σ i=j
          let N:=U.filter fun σ=>σ i≠j
          have hc : (insert i D).card=D.card+1:=card_insert_of_notMem known
          have yes : Coherent Y (insert i D) := by
            intro σ hσ τ hτ a ha
            obtain ⟨hσ,eσ⟩:=mem_filter.mp hσ;obtain ⟨hτ,eτ⟩:=mem_filter.mp hτ
            rcases mem_insert.mp ha with rfl|mem
            · exact eσ.trans eτ.symm
            · exact h _ hσ _ hτ _ mem
          have no : Coherent N D:=fun σ hσ τ hτ=>h σ (mem_filter.mp hσ).1 τ (mem_filter.mp hτ).1
          have inc : tails (.ask x next) U D (k+1)⊆tails (next (1/2)) Y (insert i D) k ∪ tails (next (miss x)) N D (k+1) := by
            intro σ hσ;obtain ⟨mem,bd⟩:=mem_filter.mp hσ
            change D.card+(k+1)≤(discoveries σ (.ask x next) D).card at bd
            by_cases hit:σ i=j
            · simp only [discoveries,e,hit,if_true] at bd
              exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem,hit⟩,by rw [hc];omega⟩)
            · simp only [discoveries,e,hit,if_false] at bd
              exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem,hit⟩,bd⟩)
          have left:=ih (1/2) Y (insert i D) yes k (by rw [hc];omega)
          have right:=ih (miss x) N D no (k+1) fit
          rw [hc,show m-(D.card+1)-k=m-D.card-(k+1) by omega] at left
          rw [Nat.choose_succ_succ,Nat.add_mul]
          exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add left right))

/-- Number of hidden bipartite matchings for which a deterministic adaptive
resistance transcript discovers at least k distinct matched edges. -/
theorem adaptive_matching_tail {q : ℕ} (A : Strategy (Request m) q) {k : ℕ} (hk : k≤m) :
    (univ.filter (fun σ : Perm m=>k≤(discoveries σ A ∅).card)).card≤q.choose k*(m-k).factorial := by
  have coh : Coherent (univ : Finset (Perm m)) (∅ : Finset (Fin m)):=by simp [Coherent]
  simpa [tails] using tails_bound A univ ∅ coh k (by simpa using hk)

end ResistanceQuery
