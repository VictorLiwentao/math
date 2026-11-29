module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Reduce

@[expose] public section
namespace HaltingColors
open Nat.Partrec.Code

/-- The ordinary universal halting problem on a natural-number coding of a program and input. -/
def K (x : ℕ) : Prop := (eval (Denumerable.ofNat Nat.Partrec.Code x.unpair.1) x.unpair.2).Dom

def coordinate (w : ℕ) (i : ℕ) : ℕ :=
  let tail := Nat.rec (motive := fun _ => ℕ) w (fun _ z => z.unpair.2) i
  tail.unpair.1

theorem comp_coordinate : Computable₂ coordinate := by
  let next := Computable.snd.comp (Computable.unpair.comp (@Computable.snd ℕ ℕ _ _))
  have tail := Computable.nat_rec (α := ℕ × ℕ) Computable.snd Computable.fst
    (next.comp (@Computable.snd (ℕ × ℕ) (ℕ × ℕ) _ _)).to₂
  exact Computable.fst.comp (Computable.unpair.comp tail)

theorem coordinate_zero (x w) : coordinate (Nat.pair x w) 0 = x := by simp [coordinate]
theorem coordinate_succ (x w i) : coordinate (Nat.pair x w) (i+1) = coordinate w i := by
  have step : Nat.rec (motive := fun _ => ℕ) (Nat.pair x w) (fun _ z => z.unpair.2) (i+1) =
      Nat.rec (motive := fun _ => ℕ) w (fun _ z => z.unpair.2) i := by
    induction i with
    | zero => simp
    | succ i ih => exact congrArg (fun z : ℕ => z.unpair.2) ih
  exact congrArg (fun z : ℕ => z.unpair.1) step

/-- One self-referential computable family queries the entry specified by the color
of the actual compiled description. No injectivity or padding of the compiler is needed. -/
theorem control {H : ℕ → Prop} (compiles : K ≤₀ H) {color : ℕ → ℕ} (c : Computable color) :
    ∃ P : ℕ → ℕ, Computable P ∧ ∀ z, H (P z) ↔ K (coordinate z (color (P z))) := by
  obtain ⟨compile,cc,rep⟩ := compiles
  let arg (a : Nat.Partrec.Code) (z : ℕ) :=
    coordinate z (color (compile (Nat.pair (Encodable.encode a) z)))
  have ac : Computable₂ arg := comp_coordinate.comp Computable.snd
    (c.comp (cc.comp (Primrec₂.natPair.to_comp.to₂.comp
      (Primrec.encode.to_comp.comp Computable.fst) Computable.snd)))
  let run (a : Nat.Partrec.Code) (z : ℕ) :=
    eval (Denumerable.ofNat Nat.Partrec.Code (arg a z).unpair.1) (arg a z).unpair.2
  have hr : Partrec₂ run := eval_part.comp
    ((Computable.ofNat _).comp (Computable.fst.comp (Computable.unpair.comp ac)))
    (Computable.snd.comp (Computable.unpair.comp ac))
  obtain ⟨e,he⟩ := fixed_point₂ hr
  refine ⟨fun z => compile (Nat.pair (Encodable.encode e) z),
    cc.comp (Primrec₂.natPair.to_comp.to₂.comp (Computable.const _) Computable.id),?_⟩
  intro z
  rw [← rep]
  simp only [K,Nat.unpair_pair,Denumerable.ofNat_encode,he]
  rfl

theorem searchable {p : ℕ → ℕ → Bool} (hp : Computable₂ p) (total : ∀ x, ∃ y,p x y = true) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ x,p x (f x) = true := by
  classical
  let f x := Nat.find (total x)
  refine ⟨f,(Partrec.rfind hp.partrec₂).of_eq_tot ?_,fun x => Nat.find_spec (total x)⟩
  intro x
  exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec (total x)).symm,
    fun {y} hy => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (total x) hy)).symm⟩

theorem select_color {H : ℕ → Prop} {color : ℕ → ℕ} (hc : Computable color) (r o : ℕ)
    (P : ℕ → ℕ) (hp : Computable P)
    (in_range : ∀ z, o ≤ color (P z) ∧ color (P z) < o+r)
    (rule : ∀ z, H (P z) ↔ K (coordinate z (color (P z)-o))) :
    ∃ i : ℕ, o ≤ i ∧ i < o+r ∧ K ≤₀ fun w => H w ∧ color w=i := by
  classical
  induction r generalizing o P with
  | zero => have contradiction := in_range 0; omega
  | succ r ih =>
    by_cases all : ∀ x, ∃ y, color (P (Nat.pair x y)) = o
    · let pred x y := decide (color (P (Nat.pair x y))=o)
      have cp : Computable₂ pred := Primrec.eq.decide.to_comp.to₂.comp
        (hc.comp (hp.comp Primrec₂.natPair.to_comp)) (Computable.const o)
      have hits : ∀ x, ∃ y,pred x y=true := fun x => (all x).imp (fun y h => decide_eq_true h)
      obtain ⟨f,cf,ok⟩ := searchable cp hits
      refine ⟨o,le_rfl,by omega,fun x => P (Nat.pair x (f x)),
        hp.comp (Primrec₂.natPair.to_comp.to₂.comp Computable.id cf),?_⟩
      intro x
      have eq : color (P (Nat.pair x (f x))) = o := of_decide_eq_true (ok x)
      change K x ↔ H (P (Nat.pair x (f x))) ∧ _
      rw [rule,eq,Nat.sub_self,coordinate_zero]
      simp
    · obtain ⟨x,skip⟩ := not_forall.mp all
      let Q w := P (Nat.pair x w)
      have rangeQ (w) : o+1 ≤ color (Q w) ∧ color (Q w) < (o+1)+r := by
        have h := in_range (Nat.pair x w)
        have n : color (Q w) ≠ o := fun e => skip ⟨w,e⟩
        change o+1 ≤ color (P _) ∧ color (P _) < _
        dsimp [Q] at n
        omega
      have ruleQ (w) : H (Q w) ↔ K (coordinate w (color (Q w)-(o+1))) := by
        have ge := (rangeQ w).1
        have ar : color (Q w)-o = (color (Q w)-(o+1))+1 := by omega
        change H (P (Nat.pair x w)) ↔ _
        rw [rule]
        change K (coordinate (Nat.pair x w) (color (Q w)-o)) ↔ _
        rw [ar,coordinate_succ]
      obtain ⟨i,lo,hi,ans⟩ := ih (o+1) Q
        (hp.comp (Primrec₂.natPair.to_comp.to₂.comp (Computable.const _) Computable.id)) rangeQ ruleQ
      exact ⟨i,by omega,by omega,ans⟩

/-- Lachlan nonsplittability in every programming system admitting an effective
translation of the universal halting problem. A total computable finite coloring
has a single color whose halting problem is many-one complete. -/
theorem nonsplittability {H : ℕ → Prop} (compiles : K ≤₀ H)
    (r : ℕ) (color : ℕ → ℕ) (hc : Computable color) (finite : ∀ z, color z < r) :
    ∃ i < r, K ≤₀ fun w => H w ∧ color w=i := by
  obtain ⟨P,hp,rule⟩ := control compiles hc
  obtain ⟨i,_,hi,full⟩ := select_color hc r 0 P hp (fun z => ⟨Nat.zero_le _,by simpa using finite (P z)⟩)
    (by simpa using rule)
  exact ⟨i,by simpa using hi,full⟩

end HaltingColors
