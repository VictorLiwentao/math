module

public import SolvedProblems.DisclosureSpaces
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.BinaryRec
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace LinearDisclosure.FigureSix
open LinearDisclosure
abbrev Edge := V × V

def edges : List Edge := [(0,4),(1,4),(1,5),(2,4),(2,5),(2,6),(3,6),(3,7)]

def selectList (es : List Edge) : ℕ → Finset Edge :=
  es.foldr (fun e tail n => if n.testBit 0 then insert e (tail (n/2)) else tail (n/2)) (fun _ => ∅)

/-- One bit selects each of the eight qualified edges in the displayed order. -/
def selected (m : Fin 256) : Finset Edge := selectList edges m.val

def encode (C : Finset Edge) (es : List Edge) : ℕ :=
  es.foldr (fun e n => Nat.bit (decide (e ∈ C)) n) 0

theorem encode_lt (C : Finset Edge) (es : List Edge) : encode C es < 2^es.length := by
  induction es with
  | nil => exact Nat.zero_lt_one
  | cons e es ih => simpa only [encode,List.foldr_cons,List.length_cons,Nat.bit_lt_two_pow_succ_iff] using ih

theorem encode_spec (C : Finset Edge) (es : List Edge) :
    selectList es (encode C es) = es.toFinset ∩ C := by
  induction es with
  | nil => simp [selectList,encode]
  | cons e es ih =>
    change (if (Nat.bit (decide (e ∈ C)) (encode C es)).testBit 0 then
      insert e (selectList es (Nat.bit (decide (e ∈ C)) (encode C es) / 2)) else
      selectList es (Nat.bit (decide (e ∈ C)) (encode C es) / 2)) = _
    rw [Nat.testBit_bit_zero,Nat.bit_div_two,ih]
    ext z
    by_cases eC : e ∈ C <;> simp [eC] <;> grind

def touched (C : Finset Edge) := C.image Prod.fst ∪ C.image Prod.snd

def Adj (C : Finset Edge) (x y : V) := (x,y) ∈ C ∨ (y,x) ∈ C

instance (C : Finset Edge) (x y : V) : Decidable (Adj C x y) := by unfold Adj; infer_instance

def Reach (R : V → V → Prop) := Relation.ReflTransGen R

/-- Endpoint adjacency, connectedness of the selected edges and an unqualified
path inside the set of vertices those edges touch. Loops in a walk can be erased. -/
def Cover (C : Finset Edge) (u v : V) :=
  (u,v) ∈ C ∧
  (∀ x ∈ touched C, ∀ y ∈ touched C, Reach (Adj C) x y) ∧
  Reach (fun x y => x ∈ touched C ∧ y ∈ touched C ∧ Adj unqualified x y) u v

theorem along {R : V → V → Prop} {x y : V} (c : V → ℕ)
    (step : ∀ x y, R x y → c x = c y) (p : Reach R x y) : c x = c y := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (step _ _ e)

def readColor (bits : ℕ) (v : V) := (bits / (8 ^ v.val)) % 8

/-- Connected components of either the selected graph or the restricted
unqualified graph, packed as one three-bit color per vertex. Each certificate
is checked against every edge of the relevant graph. -/
def componentCode (m : Fin 256) : ℕ := (#[
  16434824, 16434824, 16434824, 16434824, 16434824, 16287368, 16434824, 16270984,
  16434824, 16434824, 16434824, 16434824, 16295560, 16295562, 16434824, 16270984,
  16434824, 16320136, 16324232, 16324233, 16434824, 16320144, 16434824, 16270984,
  16434824, 16270984, 16434824, 16270984, 16434824, 16270984, 16434824, 16270984,
  16434824, 15369864, 15373960, 15373961, 15255176, 15238792, 15242888, 15242889,
  16434824, 14861960, 15124104, 15124105, 15246984, 15246986, 15124104, 14993033,
  16434824, 15271560, 15275656, 15275657, 15124104, 15271568, 15124104, 14993033,
  16434824, 14698120, 15124104, 14993033, 15124104, 14993033, 15124104, 14993033,
  16434824, 15632008, 15636104, 15636105, 15517320, 15500936, 15505032, 15505033,
  15640200, 15640202, 15640208, 15640210, 15509128, 15509130, 15541904, 15541906,
  15550088, 15533704, 15537800, 15537801, 15550096, 15533712, 15541904, 15541906,
  15541896, 15541898, 15541904, 15541906, 15541904, 15541906, 15541904, 15541906,
  16434824, 15632072, 15636168, 15636169, 15517384, 15501000, 15505096, 15505097,
  16430728, 14857864, 15120008, 15120009, 15513288, 15513291, 15120008, 14988937,
  16434824, 15566536, 15570632, 15570633, 15124104, 15566552, 15120008, 14988937,
  16430728, 14694024, 15120008, 14988937, 15120008, 14988937, 15120008, 14988937,
  16434824, 8029832, 8033928, 8033929, 7915144, 7898760, 7902856, 7902857,
  8038024, 8038026, 8038032, 8038034, 7906952, 7906954, 7939728, 7939730,
  7947912, 7931528, 7935624, 7935625, 7947920, 7931536, 7939728, 7939730,
  7939720, 7939722, 7939728, 7939730, 7939728, 7939730, 7939728, 7939730,
  6997640, 6981256, 6985352, 6985353, 6866568, 6850184, 6854280, 6854281,
  6989448, 6989450, 6989456, 6989458, 6858376, 6858378, 6891152, 6891154,
  6899336, 6882952, 6887048, 6887049, 6899344, 6882960, 6891152, 6891154,
  6891144, 6891146, 6891152, 6891154, 6891152, 6891154, 6891152, 6891154,
  16434824, 7243400, 7247496, 7247497, 7128712, 7112328, 7116424, 7116425,
  7251592, 7251594, 7251600, 7251602, 7120520, 7120522, 7153296, 7153298,
  7161480, 7145096, 7149192, 7149193, 7161488, 7145104, 7153296, 7153298,
  7153288, 7153290, 7153296, 7153298, 7153296, 7153298, 7153296, 7153298,
  5949064, 7243464, 7247560, 7247561, 7128776, 7112392, 7116488, 7116489,
  5944968, 4372104, 4896400, 4896402, 7124680, 7124683, 4896400, 4798098,
  5949064, 7177928, 7182024, 7182025, 4900496, 7177944, 4896400, 4798098,
  5944968, 4208264, 4896400, 4798098, 4896400, 4798098, 4896400, 4798098] : Array ℕ)[m.val]!

def Cut (C : Finset Edge) (c : V → ℕ) : Prop :=
  ((∀ e ∈ C, c e.1 = c e.2) ∧ ∃ x ∈ touched C, ∃ y ∈ touched C, c x ≠ c y) ∨
  ((∀ e ∈ C, c e.1 ≠ c e.2) ∧
    ∀ e ∈ unqualified, e.1 ∈ touched C → e.2 ∈ touched C → c e.1 = c e.2)

instance (C : Finset Edge) (c : V → ℕ) : Decidable (Cut C c) := by unfold Cut; infer_instance

theorem cut_excludes {C : Finset Edge} {u v : V} {c : V → ℕ} (h : Cut C c) : ¬ Cover C u v := by
  rintro ⟨mem,conn,path⟩
  rcases h with ⟨mono,x,hx,y,hy,ne⟩ | ⟨sep,mono⟩
  · apply ne (along c ?_ (conn x hx y hy))
    rintro i j (ij|ji)
    · exact mono _ ij
    · exact (mono _ ji).symm
  · apply sep _ mem (along c ?_ path)
    rintro i j ⟨hi,hj,ij|ji⟩
    · exact mono _ ij hi hj
    · exact (mono _ ji hj hi).symm

def checked (m : Fin 256) : Prop :=
  (selected m).card ≤ 4 → Cut (selected m) (readColor (componentCode m))

instance (m : Fin 256) : Decidable (checked m) := by unfold checked; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block00 : ∀ b : Fin 16, checked ⟨16*0+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block01 : ∀ b : Fin 16, checked ⟨16*1+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block02 : ∀ b : Fin 16, checked ⟨16*2+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block03 : ∀ b : Fin 16, checked ⟨16*3+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block04 : ∀ b : Fin 16, checked ⟨16*4+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block05 : ∀ b : Fin 16, checked ⟨16*5+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block06 : ∀ b : Fin 16, checked ⟨16*6+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block07 : ∀ b : Fin 16, checked ⟨16*7+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block08 : ∀ b : Fin 16, checked ⟨16*8+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block09 : ∀ b : Fin 16, checked ⟨16*9+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block10 : ∀ b : Fin 16, checked ⟨16*10+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block11 : ∀ b : Fin 16, checked ⟨16*11+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block12 : ∀ b : Fin 16, checked ⟨16*12+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block13 : ∀ b : Fin 16, checked ⟨16*13+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block14 : ∀ b : Fin 16, checked ⟨16*14+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block15 : ∀ b : Fin 16, checked ⟨16*15+b.val,by omega⟩ := by decide

theorem all_checked (m : Fin 256) : checked m := by
  have split (a b : Fin 16) : checked ⟨16*a.val+b.val,by omega⟩ := by
    fin_cases a
    · exact block00 b
    · exact block01 b
    · exact block02 b
    · exact block03 b
    · exact block04 b
    · exact block05 b
    · exact block06 b
    · exact block07 b
    · exact block08 b
    · exact block09 b
    · exact block10 b
    · exact block11 b
    · exact block12 b
    · exact block13 b
    · exact block14 b
    · exact block15 b
  have e : (⟨16*(m.val/16)+m.val%16,by omega⟩ : Fin 256) = m := Fin.ext (by dsimp; omega)
  exact e ▸ split ⟨m.val/16,by omega⟩ ⟨m.val%16,by omega⟩

theorem cover_lower (m : Fin 256) (u v : V) (h : Cover (selected m) u v) : 5 ≤ (selected m).card := by
  by_contra! small
  exact cut_excludes (all_checked m (by omega)) h

/-- The five edges 11,21,22,32,33 connect to vertex 1 and cover the
unqualified walk 1,6,0,5. -/
theorem cover_witness : (selected 55).card = 5 ∧ Cover (selected 55) 1 5 := by
  let C := selected 55
  have edge {i j : V} (h : Adj C i j) : Reach (Adj C) i j := Relation.ReflTransGen.single h
  have fromOne (x : V) (hx : x ∈ touched C) : Reach (Adj C) 1 x := by
    fin_cases x
    · exact (edge (j:=4) (by decide)).trans (edge (by decide))
    · exact .refl
    · exact (edge (j:=5) (by decide)).trans (edge (by decide))
    · exact False.elim ((by decide : (3:V) ∉ touched C) hx)
    · exact edge (by decide)
    · exact edge (by decide)
    · exact ((edge (j:=5) (by decide)).trans (edge (j:=2) (by decide))).trans (edge (by decide))
    · exact False.elim ((by decide : (7:V) ∉ touched C) hx)
  have reverse {x y : V} (p : Reach (Adj C) x y) : Reach (Adj C) y x := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact (edge (Or.symm e)).trans ih
  have step {i j : V} (hi : i ∈ touched C) (hj : j ∈ touched C) (h : Adj unqualified i j) :
      Reach (fun x y => x ∈ touched C ∧ y ∈ touched C ∧ Adj unqualified x y) i j :=
    Relation.ReflTransGen.single ⟨hi,hj,h⟩
  refine ⟨by decide,by decide,fun x hx y hy => (reverse (fromOne x hx)).trans (fromOne y hy),?_⟩
  exact ((step (j:=6) (by decide) (by decide) (by decide)).trans
    (step (j:=0) (by decide) (by decide) (by decide))).trans (step (by decide) (by decide) (by decide))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem cover_lower_set (C : Finset Edge) (hc : C ⊆ qualified) (u v : V) (h : Cover C u v) :
    5 ≤ C.card := by
  let m : Fin 256 := ⟨encode C edges,encode_lt C edges⟩
  have all : edges.toFinset = qualified := by decide
  have hm : selected m = C := (encode_spec C edges).trans (all ▸ Finset.inter_eq_right.mpr hc)
  exact hm ▸ cover_lower m u v (hm.symm ▸ h)

inductive Walk : ℕ → V → V → Prop
  | nil (u : V) : Walk 0 u u
  | step {n u v w} : Adj unqualified u v → Walk n v w → Walk (n+1) u w

theorem shortest (n : ℕ) (u v : V) (h : (u,v) ∈ qualified) (w : Walk n u v) : 3 ≤ n := by
  have zero : ∀ i : V, (i,i) ∉ qualified := by decide
  have one : ∀ i j : V, (i,j) ∈ qualified → ¬ Adj unqualified i j := by decide
  have two : ∀ i j k : V, (i,k) ∈ qualified → Adj unqualified i j → ¬ Adj unqualified j k := by decide
  cases w with
  | nil => exact (zero _ h).elim
  | step e w =>
    cases w with
    | nil => exact (one _ _ h e).elim
    | step f w =>
      cases w with
      | nil => exact (two _ _ _ h e f).elim
      | step => omega

theorem distance_attained : (1,5) ∈ qualified ∧ Walk 3 1 5 := by
  exact ⟨by decide,.step (v:=6) (by decide) (.step (v:=0) (by decide) (.step (by decide) (.nil _)))⟩

end LinearDisclosure.FigureSix
