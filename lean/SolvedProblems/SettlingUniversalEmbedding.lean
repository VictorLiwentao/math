module

public import SolvedProblems.SettlingUniversalOrder

@[expose] public section

namespace StrongSettling.Universal

/-- On seeing point n, extend the previously chosen upper set. Earlier
comparabilities force membership or nonmembership. A free choice reads bit n. -/
def assigned (r : ℕ → ℕ → Prop) (z : ℕ) (n : ℕ) : Prop :=
  (∃ i : Fin n, r i n ∧ assigned r z i.val) ∨
  (z.testBit n ∧ ∀ j : Fin n, r n j → assigned r z j.val)
termination_by n

theorem consistent {r : ℕ → ℕ → Prop} (trans : ∀ {a b c}, r a b → r b c → r a c)
    (z m : ℕ) : ∀ i<m, ∀ j<m, r i j → assigned r z i → assigned r z j := by
  induction m with
  | zero => simp
  | succ n ih =>
    intro i hi j hj rel hit
    by_cases je : j=n
    · subst j
      by_cases ie : i=n
      · simpa [ie] using hit
      · rw [assigned]
        exact Or.inl ⟨⟨i,by omega⟩,rel,hit⟩
    · by_cases ie : i=n
      · subst i
        rw [assigned] at hit
        rcases hit with ⟨k,rk,yes⟩ | ⟨_,next⟩
        · exact ih _ k.isLt _ (by omega) (trans rk rel) yes
        · exact next ⟨j,by omega⟩ rel
      · exact ih _ (by omega) _ (by omega) rel hit

theorem agree {r : ℕ → ℕ → Prop} {z w : ℕ} (n : ℕ)
    (h : ∀ i≤n, z.testBit i=w.testBit i) : assigned r z n ↔ assigned r w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [assigned,assigned]
    have prior (i : Fin n) : assigned r z i ↔ assigned r w i :=
      ih i i.isLt fun k hk => h _ (hk.trans i.isLt.le)
    simp only [prior,h n le_rfl]

def pack : ℕ → (ℕ → Bool) → ℕ
  | 0,_ => 0
  | n+1,f => Nat.bit (f 0) (pack n fun i => f (i+1))

theorem pack_bit (n) (f : ℕ → Bool) (i : ℕ) (hi : i<n) : (pack n f).testBit i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => apply Nat.testBit_bit_zero
    | succ i => rw [pack,Nat.testBit_bit_succ,ih _ _ (by omega)]

theorem realize_upper {r : ℕ → ℕ → Prop} {U : ℕ → Prop}
    (up : ∀ {i j}, r i j → U i → U j) (k : ℕ) :
    ∃ z, ∀ n≤k, assigned r z n ↔ U n := by
  classical
  let z := pack (k+1) (fun i => decide (U i))
  have bit (n) (hn : n≤k) : z.testBit n ↔ U n := by
    rw [show z.testBit n=decide (U n) from pack_bit _ _ _ (by omega),decide_eq_true_eq]
  refine ⟨z,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [assigned]
    constructor
    · rintro (⟨i,hrel,hmem⟩|⟨hbit,_⟩)
      · exact up hrel ((ih _ i.isLt (i.isLt.le.trans hn)).mp hmem)
      · exact (bit _ hn).mp hbit
    · intro h
      exact Or.inr ⟨(bit _ hn).mpr h,fun j rel => (ih _ j.isLt (j.isLt.le.trans hn)).mpr (up rel h)⟩

noncomputable def represent (r : ℕ → ℕ → Prop) (n : ℕ) : Table := by
  classical exact (2^(n+1)-1,List.ofFn (fun i : Fin (2^(n+1)) => decide (assigned r i.val n)))

theorem accepts_represent (r : ℕ → ℕ → Prop) (n z : ℕ) : accepts (represent r n) z ↔ assigned r z n := by
  classical
  have per : period (represent r n)=2^(n+1) := Nat.sub_add_cancel Nat.one_le_two_pow
  unfold accepts
  rw [per]
  have small := Nat.mod_lt z (Nat.two_pow_pos (n+1))
  change (List.ofFn (fun i : Fin (2^(n+1)) => decide (assigned r i.val n))).getD (z % 2^(n+1)) false ↔ _
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos small,Option.getD_some,decide_eq_true_eq]
  exact agree _ (fun i hi => by simp [Nat.testBit_mod_two_pow,show i<n+1 by omega])

theorem contained_represent {r : ℕ → ℕ → Prop} (refl : ∀ n,r n n)
    (trans : ∀ {a b c},r a b → r b c → r a c) (i j) :
    contained (represent r i) (represent r j) ↔ r i j := by
  rw [contained_iff]
  simp only [accepts_represent]
  constructor
  · intro imp
    obtain ⟨z,h⟩ := realize_upper (r:=r) (U:=r i) (fun h1 h2 => trans h2 h1) (max i j)
    exact (h _ (le_max_right ..)).mp (imp z ((h _ (le_max_left ..)).mpr (refl i)))
  · intro rel z hit
    exact consistent (r:=r) trans z (max i j+1) i (by omega) j (by omega) rel hit

/-- A single computable strict partial order on the natural numbers contains
a full induced copy of every countable partial order, including noncomputably
presented orders. The embedding itself need not be computable. -/
theorem computable_universal (α : Type*) [PartialOrder α] [Countable α] :
    Computable₂ strict ∧ (∀ a, strict a a = false) ∧
      (∀ a b c, strict a b → strict b c → strict a c) ∧
      ∃ f : α → ℕ, Function.Injective f ∧ ∀ a b, a<b ↔ strict (f a) (f b) := by
  classical
  refine ⟨strict_computable,strict_irrefl,fun _ _ _ => strict_trans,?_⟩
  cases isEmpty_or_nonempty α with
  | inl empty => letI := empty; exact ⟨fun a => isEmptyElim a,fun a => isEmptyElim a,fun a => isEmptyElim a⟩
  | inr non =>
    letI := non
    obtain ⟨s,hs⟩ := exists_surjective_nat α
    choose p hp using hs
    let r (i j : ℕ) := s i ≤ s j
    let f (a : α) := Encodable.encode (represent r (p a))
    have tab (a) : table (f a) = represent r (p a) := by simp [f,table]
    have incl (a b : α) : contained (table (f a)) (table (f b)) ↔ a≤b := by
      rw [tab,tab,contained_represent (r:=r) (fun _ => le_rfl) (fun h₁ h₂ => le_trans h₁ h₂)]
      simp [r,hp]
    refine ⟨f,?_,?_⟩
    · intro a b h
      apply le_antisymm
      · apply (incl a b).mp
        rw [h]; exact (incl b b).mpr le_rfl
      · apply (incl b a).mp
        rw [h]; exact (incl b b).mpr le_rfl
    · intro a b
      change a<b ↔ (contained (table (f a)) (table (f b)) && !contained (table (f b)) (table (f a))) = true
      rw [Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,incl,incl,lt_iff_le_not_ge]

end StrongSettling.Universal
