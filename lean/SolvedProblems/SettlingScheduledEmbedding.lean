module

public import SolvedProblems.SettlingSwitchingOrders
public import SolvedProblems.SettlingDominance
public import SolvedProblems.SettlingIntervals
public import SolvedProblems.SettlingUseBound

@[expose] public section

open Filter Nat.Partrec.Code
open scoped Computability

namespace StrongSettling

theorem IdentityUse.bounded {a b : ℕ → ℕ} (h : IdentityUse a b) : BoundedUse a b := by
  obtain ⟨p,hp,ok⟩ := h
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hp)
  exact ⟨id,Computable.id,monotone_id,fun _ => le_rfl,c,fun n => by simpa [hc] using ok n⟩

/-- The finite stage conditions needed from the moving-marker realization.
The bounded-use and strong orders themselves do not occur in this hypothesis. -/
def ScheduledResponses (A : ℕ → Enumeration) (M : ℕ → ℕ → ℕ) : Prop :=
  ∀ p q F G, Computable F → Computable G → Monotone F → Monotone G →
    ∀ᶠ k in atTop, Universal.ordered (k+1) q p →
      ∃ s u, G (M p (k+1)) ≤ u ∧ Responses (A p) (A q) F (M p k) s u

theorem scheduled_comparisons {A : ℕ → Enumeration} {M : ℕ → ℕ → ℕ}
    (grow : ∀ p, StrictMono (M p)) (acts : ScheduledResponses A M)
    (late : ∀ p, ∀ᶠ n in atTop, n ≤ (A p).modulus n) {p q : ℕ} (ne : p≠q) :
    (Universal.strict p q ↔ Strong (A p) (A q)) ∧
    (Universal.strict p q ↔ BoundedUse (A p).answer (A q).answer) ∧
    (Universal.strict p q → IdentityUse (A p).answer (A q).answer) := by
  have succT : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    (strictMono_nat_of_lt_succ (f:=fun k : ℕ => k+1) (fun _ => by simp)).tendsto_atTop
  have yes (rel : Universal.strict p q) : Strong (A p) (A q) := by
    apply row_comparison _ _ _ (grow q)
    intro F G cf cg mf mg
    filter_upwards [acts q p F G cf cg mf mg,succT.eventually (Universal.preserve rel)] with k rules comp
    exact rules comp
  have no (rel : ¬Universal.strict p q) : ¬BoundedUse (A p).answer (A q).answer := by
    have no := fun h => (Universal.weak_iff.mp h).elim ne rel
    have rev := Universal.reverse_often no
    apply no_bounded_use_of_gaps _ _ (late q)
    intro f g cf cg
    obtain ⟨F,cF,mF,bF⟩ := monotone_envelope cf
    obtain ⟨G,cG,mG,bG⟩ := monotone_envelope cg
    apply frequently_atTop.mpr
    intro N
    obtain ⟨K,rules⟩ := eventually_atTop.mp (acts p q F G cF cG mF mG)
    obtain ⟨l,large,switch⟩ := frequently_atTop.mp rev (max K N+1)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=l) (by omega)
    obtain ⟨s,u,sz,res⟩ := rules k (by omega) switch
    have gap := interval_domination _ _ _ _ mF mG (le_refl (M p k)) (grow p (Nat.lt_succ_self k)) sz res
    exact ⟨M p k,(show N≤k by omega).trans ((grow p).id_le _),
      (bF _).trans_lt ((mF ((A q).modulus_mono (bG _))).trans_lt gap)⟩
  have pos (rel : Universal.strict p q) := (strong_imp_reducible _ _ (yes rel)).1
  refine ⟨⟨yes,fun h => by by_contra! no'; exact no no' (strong_imp_reducible _ _ h).1.bounded⟩,
    ⟨fun h => (pos h).bounded,fun h => by by_contra! no'; exact no no' h⟩,pos⟩

/-- Every countable order, with one and the same Turing degree throughout
each copy, conditional on realizing the explicit computable schedule by rows
with the stated local responses, dominant times and the prescribed degree. -/
theorem single_degree_from_rows (D : Enumeration) {A : ℕ → Enumeration} {M : ℕ → ℕ → ℕ}
    (grow : ∀ p, StrictMono (M p)) (acts : ScheduledResponses A M)
    (late : ∀ p, ∀ᶠ n in atTop, n ≤ (A p).modulus n)
    (degree : ∀ p, ((A p).answer : ℕ →. ℕ) ≡ᵀ (D.answer : ℕ →. ℕ))
    (α : Type*) [PartialOrder α] [Countable α] :
    ∃ E : α → Enumeration, (∀ a, ((E a).answer : ℕ →. ℕ) ≡ᵀ (D.answer : ℕ →. ℕ)) ∧
      ∀ a b, a≠b → (a<b ↔ Strong (E a) (E b)) ∧
        (a<b ↔ BoundedUse (E a).answer (E b).answer) ∧
        (a<b → IdentityUse (E a).answer (E b).answer) := by
  obtain ⟨_,_,_,f,inj,emb⟩ := Universal.computable_universal α
  refine ⟨fun a => A (f a),fun _ => degree _,?_⟩
  intro a b ne
  obtain ⟨strong,wtt,id⟩ := scheduled_comparisons grow acts late (fun h => ne (inj h))
  exact ⟨(emb ..).trans strong,(emb ..).trans wtt,fun h => id ((emb ..).mp h)⟩

end StrongSettling
