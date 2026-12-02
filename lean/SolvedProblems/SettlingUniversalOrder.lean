module

public import SolvedProblems.SettlingBoundedSearch
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace StrongSettling

namespace Universal

abbrev Table := ℕ × List Bool

def period (a : Table) := a.1+1
def accepts (a : Table) (z : ℕ) := a.2.getD (z % period a) false
def table (n : ℕ) : Table := (Encodable.decode (α:=Table) n).getD (0,[])

def checkAll (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive:=fun _ => Bool) (p 0) (fun i prev => prev && p (i+1)) n

theorem checkAll_eq (p : ℕ → Bool) (n : ℕ) : checkAll p n = allThrough p n := by
  induction n with | zero => rfl | succ i ih => exact congrArg (· && p (i+1)) ih

def contained (a b : Table) := checkAll (fun z => !(accepts a z) || accepts b z) (period a*period b)
def strict (x y : ℕ) := contained (table x) (table y) && !(contained (table y) (table x))

theorem contained_iff (a b : Table) : contained a b ↔ ∀ z, accepts a z → accepts b z := by
  rw [contained,checkAll_eq,allThrough_iff]
  constructor
  · intro h z
    let r := z % (period a*period b)
    have pos : 0<period a*period b := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hit := h r (Nat.mod_lt _ pos).le
    have eq1 : accepts a r=accepts a z := by
      unfold accepts r
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]
    have eq2 : accepts b r=accepts b z := by
      unfold accepts r
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left ..)]
    rw [eq1,eq2] at hit
    cases ca : accepts a z <;> cases cb : accepts b z <;> simp_all
  · intro h z _
    cases ca : accepts a z with
    | false => simp
    | true => simp [h z ca]

theorem strict_trans {a b c} (h : strict a b) (g : strict b c) : strict a c := by
  simp only [strict,Bool.and_eq_true,Bool.not_eq_true'] at *
  have trans {p q r} (hp : contained p q) (hq : contained q r) : contained p r :=
    (contained_iff ..).mpr fun z x => (contained_iff ..).mp hq z ((contained_iff ..).mp hp z x)
  refine ⟨trans h.1 g.1,?_⟩
  cases e : contained (table c) (table a) with
  | false => rfl
  | true => have no := trans e h.1; simp [no] at g

theorem strict_irrefl (a) : strict a a = false := by simp [strict]

theorem allThrough_effective {α : Type*} [Primcodable α] (p : α → ℕ → Bool) (cp : Computable₂ p)
    (b : α → ℕ) (cb : Computable b) : Computable fun x => allThrough (p x) (b x) := by
  let both := (Primrec.to_comp (Primrec.dom_bool₂ (· && ·))).to₂
  refine (Computable.nat_rec cb (cp.comp Computable.id (Computable.const 0))
    (both.comp (Computable.snd.comp Computable.snd)
      (cp.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro a; generalize b a = n
  induction n with | zero => rfl | succ n ih => exact congrArg (· && p a (n+1)) ih

theorem strict_computable : Computable₂ strict := by
  have dec : Computable table := (Primrec.option_getD.comp Primrec.decode (Primrec.const (0,[]))).to_comp
  have per : Computable period := Computable.succ.comp Computable.fst
  have acc : Computable₂ accepts :=
    ((Primrec.list_getD false).to_comp.to₂.comp
      (Computable.snd.comp Computable.fst) (Primrec.nat_mod.to_comp.to₂.comp Computable.snd (per.comp Computable.fst))).to₂
  have part : Computable₂ contained := by
    unfold contained
    simp_rw [checkAll_eq]
    apply allThrough_effective
    · have a := acc.comp (Computable.fst.comp (Computable.fst (α:=Table × Table) (β:=ℕ))) Computable.snd
      have b := acc.comp (Computable.snd.comp (Computable.fst (α:=Table × Table) (β:=ℕ))) Computable.snd
      exact ((Primrec.dom_bool₂ (fun x y => !x || y)).to_comp.to₂.comp a b).to₂
    · exact (Primrec.nat_mul.to_comp.to₂.comp (per.comp Computable.fst) (per.comp Computable.snd))
  have a := part.comp (dec.comp (Computable.fst (α:=ℕ) (β:=ℕ))) (dec.comp Computable.snd)
  have b := part.comp (dec.comp (Computable.snd (α:=ℕ) (β:=ℕ))) (dec.comp Computable.fst)
  exact ((Primrec.dom_bool₂ (fun x y => x && !y)).to_comp.to₂.comp a b).to₂

end Universal
end StrongSettling
