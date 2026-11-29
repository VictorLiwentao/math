module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Count
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace MajorityShuffle
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

abbrev Point := Fin 6
abbrev Key := Fin 60

/-- Each six consecutive three-bit digits list one permutation's images
of the six points. The keys are ordered lexicographically by these images. -/
def table : ℕ := 0x5a95a06581175181d21c55c2154c43444cd2a3163285642b0266ca0a70aa1c2c55052d441d31d40c46b12b444421ae142b22a8ea22306c4ec0530a52e508b3150d530360ca8c62a0cd88d0e2a44684a5a82b2ab80a85d09d8420d4a540e9615855621885645899a23463a11a9c05ca8188ba0b8a8a53813a6050d60d5186654256506ac22c688

def act (k : Key) (x : Point) : Point :=
  ⟨((table >>> (18*k.val+3*x.val)) % 8) % 6,Nat.mod_lt _ (by decide)⟩

/-- Six-bit inverse keys, in the same order. -/
def inverseTable : ℕ := 0xee3b1bc188744ce977bdd9f9ad744db5ac59ea2d6048fb9ce26936a9640ccdfa557b2a142ca1081c3149182040
def inverseKey (k : Key) : Key :=
  ⟨((inverseTable >>> (6*k.val)) % 64) % 60,Nat.mod_lt _ (by decide)⟩

theorem inverse_table : ∀ (k : Key) (x : Point), act (inverseKey k) (act k x) = x ∧
    act k (act (inverseKey k) x) = x := of_decide_eq_true rfl

def perm (k : Key) : Equiv.Perm Point where
  toFun := act k
  invFun := act (inverseKey k)
  left_inv x := (inverse_table k x).1
  right_inv x := (inverse_table k x).2

/-- Dispatch by the images of 0,1,2. Slots outside the sixty valid triples
are unused. -/
def dispatch : ℕ := 0x3be80000000e78037000036035d00000000cf2000000031c0000000000000002f02eb40b00000ac000002a000a40a000000009e60000250240000000000230008808400200007de00000001d00001c6c06800000190006000000000000005c00165400005000134800004400000103c000e00000034000c00000000000b00a0000002480000001c01801440000000c0000080001000000000000000
def identify (f : Point → Point) : Key :=
  ⟨((dispatch >>> (6*(36*(f 0).val+6*(f 1).val+(f 2).val))) % 64) % 60,Nat.mod_lt _ (by decide)⟩
def mulKey (a b : Key) := identify (act a ∘ act b)

theorem identify_table : ∀ k, identify (act k) = k := of_decide_eq_true rfl

theorem perm_injective : Function.Injective perm := by
  intro a b eq
  have hs (x : Point) := DFunLike.congr_fun eq x
  exact (identify_table a).symm.trans ((congrArg identify (funext hs)).trans (identify_table b))

def closedRow (a : Key) := ∀ (b : Key) (x : Point), act (mulKey a b) x = act a (act b x)

set_option maxHeartbeats 8000000 in
theorem closed : ∀ a, closedRow a := by unfold closedRow; exact of_decide_eq_true rfl

def group : Subgroup (Equiv.Perm Point) where
  carrier := Set.range perm
  one_mem' := ⟨0,Equiv.ext (by decide : ∀ x, act 0 x = x)⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨mulKey a b,Equiv.ext (closed a b)⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨inverseKey a,Equiv.ext (fun _ => rfl)⟩

theorem group_order : Nat.card group = 60 := by
  let e : Key ≃ group := Equiv.ofInjective perm perm_injective
  simpa using (Nat.card_congr e).symm

/-- The six-bit mask records exactly which cards are red. Each input bit
chooses one member of the corresponding committed public pair. -/
def transcript (a b c : Bool) (k : Key) : Fin 64 :=
  ⟨(2^(act k (if a then 1 else 0)).val + 2^(act k (if b then 5 else 2)).val +
    2^(act k (if c then 3 else 4)).val) % 64, Nat.mod_lt _ (by decide)⟩

/-- Each bit of the published transcript describes exactly the visible
color at that position. All three other card backs are black. -/
theorem full_deck : ∀ a b c k (p : Point),
    (transcript a b c k).val.testBit p.val = true ↔
    p = act k (if a then 1 else 0) ∨ p = act k (if b then 5 else 2) ∨
      p = act k (if c then 3 else 4) := of_decide_eq_true rfl

def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)

def positive : List (Fin 64) := [7,19,37,25,41,14,42,50,28,52]
def negative : List (Fin 64) := [11,35,13,21,49,22,38,26,44,56]

def decodes (v : Fin 64) := positive.contains v

def occurrences (a b c : Bool) (v : Fin 64) :=
  (List.ofFn (transcript a b c)).count v

set_option maxRecDepth 12000 in
theorem correct : ∀ a b c k, decodes (transcript a b c k) = majority a b c := of_decide_eq_true rfl

def PrivateAt (a b c : Bool) := ∀ v : Fin 64, occurrences a b c v =
  if (if majority a b c then positive else negative).contains v then 6 else 0

theorem privacy0 : PrivateAt false false false := by unfold PrivateAt; exact of_decide_eq_true rfl
theorem privacy1 : PrivateAt false false true := by unfold PrivateAt; exact of_decide_eq_true rfl
theorem privacy2 : PrivateAt false true false := by unfold PrivateAt; exact of_decide_eq_true rfl
theorem privacy3 : PrivateAt false true true := by unfold PrivateAt; exact of_decide_eq_true rfl
theorem privacy4 : PrivateAt true false false := by unfold PrivateAt; exact of_decide_eq_true rfl
theorem privacy5 : PrivateAt true false true := by unfold PrivateAt; exact of_decide_eq_true rfl
theorem privacy6 : PrivateAt true true false := by unfold PrivateAt; exact of_decide_eq_true rfl
theorem privacy7 : PrivateAt true true true := by unfold PrivateAt; exact of_decide_eq_true rfl

/-- Correctness for every shuffle and the exact distribution of the full
opened deck, simulated using only the output bit. -/
theorem private_majority :
    Nat.card group = 60 ∧ positive.Nodup ∧ negative.Nodup ∧ positive.length = 10 ∧
    negative.length = 10 ∧ (∀ a b c k, decodes (transcript a b c k) = majority a b c) ∧
    ∀ a b c, PrivateAt a b c := by
  refine ⟨group_order,by decide,by decide,rfl,rfl,correct,?_⟩
  intro a b c
  cases a <;> cases b <;> cases c <;> first
  | exact privacy0
  | exact privacy1
  | exact privacy2
  | exact privacy3
  | exact privacy4
  | exact privacy5
  | exact privacy6
  | exact privacy7

end MajorityShuffle
