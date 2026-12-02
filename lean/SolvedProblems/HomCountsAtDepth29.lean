module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
namespace BoundedHomCounts.Marker

abbrev V := Fin 13

def rows : Array Nat := #[1666,2137,5656,166,390,3336,1410,4185,4720,2309,101,4642,2436]
def mask (v : V) := rows[v.val]!
def edge (u v : V) : Bool := (mask u).testBit v.val

abbrev Domains := Vector Nat 13

def expand (m : Nat) (xs : List V) : Nat :=
  xs.foldr (fun z acc => if m.testBit z.val then mask z ||| acc else acc) 0

def restrictAt (d : Domains) (v w : V) : Domains :=
  if edge v w then d.set v.val (d[v.val] &&& expand d[w.val] (List.finRange 13)) else d

def step (d : Domains) (op : Nat) :=
  restrictAt d ⟨(op/13)%13,Nat.mod_lt _ (by decide)⟩ ⟨op%13,Nat.mod_lt _ (by decide)⟩

inductive Search
  | impossible (v : V)
  | done
  | narrow (steps : List Nat) (next : Search)
  | split (v : V) (next : V → Search)

def accepts : Search → Domains → Bool
  | .impossible v, d => d[v.val] == 0
  | .done, d => (List.finRange 13).all fun v => d[v.val] == 2 ^ v.val
  | .narrow steps t, d => accepts t (steps.foldl step d)
  | .split v next, d => (List.finRange 13).all fun z =>
      !(d[v.val].testBit z.val) || accepts (next z) (d.set v.val (2 ^ z.val))

set_option maxRecDepth 4096 in
/-- Each narrowing instruction 13x+y removes images of x incompatible with all remaining images of y. A split checks all admissible images of its selected vertex. -/
def certificateTree : Search :=
(.split 1 ![
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![.impossible 0,
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 3 ![.impossible 3,.impossible 3,.impossible 3,.impossible 3,.impossible 3,.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109] (.impossible 8)),.impossible 3,
(.narrow [29,54,68,94,108,109,119,125,132,148,152] (.impossible 11)),
(.narrow [29,54,68,94,108,109,119,125,132,148,152] (.impossible 11)),.impossible 3,.impossible 3]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,103,108,109,113,125,135,148,152,158,163,167] (.impossible 12)),.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,163,73,86,128,136,35,75,113] ((.split 7 ![.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7]))),.impossible 0,.impossible 0]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 7 ![.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109,125,135,136,152,163,29,36,38,41,54,73,75,88,109,125,148,44,60] (.done)),.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7]))),.impossible 0,.impossible 0,
(.narrow [91,117,130,163,35,38,41,54,75,109,113,148,158,73,86] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8))]))),
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,103,108,109,113,119,132,148,152,158,46,59,68,85,86] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2]))),.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,103,108,109,113,125,135,148,152,158,29,46,59,68,85,86] ((.split 2 ![.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2]))),.impossible 0]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,35,38,41,46,54,59,75,85,109,113,148,158,73,86] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,108,109,113,119,132,148,158,73,86,103] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,35,38,41,46,54,59,75,85,109,113,148,158,73,86] ((.split 2 ![.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),
(.narrow [91,117,130,152,163,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2]))),.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,108,109,113,125,148,158,29,73,86,103,132] ((.split 2 ![
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2])))]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![.impossible 0,
(.narrow [91,117,130,163,35,38,41,54,75,109,113,148,158,73,86] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8))]))),
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,103,108,109,113,125,135,148,158,29,73,86,103,132] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,.impossible 0]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![.impossible 0,
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,73,86,128,136,148,128] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2]))),
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,73,86,128,136,148] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 3 ![.impossible 3,
(.narrow [29,54,68,94,108,109] (.impossible 8)),
(.narrow [29,54,68,94,108,109,119,125] (.impossible 9)),.impossible 3,.impossible 3,.impossible 3,.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109,119,125,132,148,152] (.impossible 11)),.impossible 3,.impossible 3,.impossible 3,.impossible 3]))),
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,119,132,148,158,73,86,103,128,136] ((.split 2 ![
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,108,109,113,125,148,158,29,73,86,103,128,132,136] ((.split 2 ![
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,
(.narrow [91,117,130,152,163,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 7 ![.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7]))),
(.narrow [91,117,130,152,163,167,35,41,46,54,59,68,75,85,108,113,148,29,86] ((.split 3 ![.impossible 3,.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109] (.impossible 8)),.impossible 3,.impossible 3,.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109] (.impossible 8)),.impossible 3,.impossible 3,.impossible 3,.impossible 3]))),.impossible 0]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![.impossible 0,
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,163,73,86,128,136,155,35,41,54,75,94,113,128,86,136] ((.split 2 ![.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 3 ![.impossible 3,
(.narrow [29,54,68,94,108,109] (.impossible 8)),.impossible 3,.impossible 3,.impossible 3,.impossible 3,.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109,119,125,132,148,152] (.impossible 11)),.impossible 3,
(.narrow [29,54,68,94,108,109,119,125] (.impossible 9)),.impossible 3,.impossible 3]))),
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,163,73,86,128,136,155,35,41,54,75,113,86] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2]))),.impossible 0,.impossible 0]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,103,108,109,113,125,135,148,152,158,163,167] (.impossible 12)),.impossible 0,.impossible 0,
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,163,73,86,128,136,155,35,41,54,75,113,86] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2]))),
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 7 ![.impossible 7,
(.narrow [46,59,68,85,108,109,125,135,148,152,163,167] (.impossible 12)),
(.narrow [46,59,68,85,108,125,135,148,163,167] (.impossible 12)),.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7]))),.impossible 0,
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 7 ![.impossible 7,
(.narrow [46,59,68,85,108,109,125,135,152,163,29,38,41,54,73,88,116,125,152,155,60,73,86,135,30,36] (.impossible 2)),.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136,148] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2])))]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,108,109,113,148,158,73,86,148] ((.split 2 ![
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2]))),
(.narrow [91,117,130,152,163,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,163,73,86,128,136,155,35,41,54,75,113,86] ((.split 2 ![
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,108,109,113,148,158,73,86] ((.split 2 ![.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,163,73,86,128,136,155,35,41,54,75,113,86] ((.split 2 ![.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 7 ![.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,125,135,148,163,167,29,38,41,54,68,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109,125,135,136,148,152,163,29,36,38,41,54,68,73,88,108,109] (.impossible 8)),.impossible 7])))]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,103,108,109,113,125,135,148,158,29,73,86,128,136] ((.split 2 ![.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 7 ![.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109,125,135,136,152,163,29,36,38,41,54,68,73,88,108,109] (.impossible 8))]))),.impossible 0]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,108,109,113,148,158,29,73,86] ((.split 3 ![.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109] (.impossible 8)),.impossible 3,.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109] (.impossible 8)),.impossible 3,.impossible 3,.impossible 3,.impossible 3,.impossible 3,.impossible 3]))),.impossible 0,
(.narrow [91,117,130,152,163,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2]))),.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 7 ![.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7]))),
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,108,109,113,125,148,158,29,73,86,103,132] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,.impossible 0,.impossible 0]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,108,109,113,148,158,73,86,128,136] ((.split 2 ![.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,163,35,41,54,68,75,94,108,113,148,163,86,128,136,35,75,113] ((.split 7 ![.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7]))),.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 7 ![
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,
(.narrow [46,59,68,85,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7,.impossible 7,
(.narrow [46,59,68,85,108,109,125,135,136,152,163,29,36,38,41,54,68,73,88,108,109] (.impossible 8)),.impossible 7,.impossible 7,.impossible 7,.impossible 7]))),.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,103,108,109,113,125,135,148,152,158,163,167] (.impossible 12))]))),
(.narrow [1,40,53,68,79,91,108,109,117,125,130,135,144,163,167,29,35,73,103] ((.split 0 ![.impossible 0,.impossible 0,
(.narrow [91,117,130,163,35,38,41,54,68,75,94,108,109,113,148,158,163,73,86,128,136,155,35,41,54,75,113,86] ((.split 2 ![
(.narrow [41,54,68,94,108,109] (.impossible 8)),
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2]))),.impossible 0,.impossible 0,.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,103,108,109,113,119,132,148,158,73,86,128,136] ((.split 2 ![.impossible 2,.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2,.impossible 2,.impossible 2,
(.narrow [41,54,68,94,108,109] (.impossible 8)),.impossible 2,.impossible 2]))),
(.narrow [91,117,130,163,35,41,54,75,113,148,86] ((.split 3 ![.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109,119,125] (.impossible 9)),.impossible 3,.impossible 3,.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109,119,125,132,148,152] (.impossible 11)),.impossible 3,.impossible 3,.impossible 3,
(.narrow [29,54,68,94,108,109] (.impossible 8)),.impossible 3]))),.impossible 0,.impossible 0,
(.narrow [91,117,130,152,163,167,35,38,41,46,54,59,68,75,85,94,103,108,109,113,125,135,148,152,158,163,167] (.impossible 12)),.impossible 0])))])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem certified : accepts certificateTree (.replicate 13 8191) = true := by decide

end BoundedHomCounts.Marker
end

section
namespace BoundedHomCounts.Marker
def Compatible (f : V → V) (d : Domains) := ∀ v : V, d[v.val].testBit (f v).val = true

theorem expand_valid (m : Nat) (xs : List V) (b v : V) (mem : b∈xs)
    (h : m.testBit b.val) (adj : edge b v) : (expand m xs).testBit v.val := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    change (if m.testBit x.val then mask x ||| expand m xs else expand m xs).testBit _ = true
    rcases List.mem_cons.mp mem with rfl|inside
    · simp only [if_pos h,Nat.testBit_or,Bool.or_eq_true]; exact Or.inl adj
    · have tail := ih inside
      by_cases hb : m.testBit x.val <;> simp [hb,Nat.testBit_or,tail]

theorem restrict_valid (f : V → V) (h : ∀ v w, edge v w → edge (f v) (f w))
    (d : Domains) (valid : Compatible f d) (v w : V) : Compatible f (restrictAt d v w) := by
  intro a
  unfold restrictAt
  split
  next e =>
    by_cases eq : v=a
    · subst a
      rw [Vector.getElem_set_self,Nat.testBit_and,Bool.and_eq_true]
      have sym : ∀ x y : V, edge x y = edge y x := by decide
      exact ⟨valid v,expand_valid _ _ (f w) (f v) (by simp) (valid w) ((sym _ _).trans (h v w e))⟩
    · rw [Vector.getElem_set_ne _ _ (fun ne => eq (Fin.ext ne))]; exact valid a
  next => exact valid a

theorem accepts_sound (f : V → V) (h : ∀ v w, edge v w → edge (f v) (f w))
    (t : Search) (d : Domains) (valid : Compatible f d) (proof : accepts t d = true) :
    ∀ x, f x = x := by
  induction t generalizing d with
  | impossible v =>
    have empty : d[v.val] = 0 := beq_iff_eq.mp proof
    have contra := valid v; simp [empty] at contra
  | done =>
    intro x
    have eq := beq_iff_eq.mp (List.all_eq_true.mp proof x (by simp))
    have bit := valid x
    rw [eq,Nat.testBit_two_pow] at bit
    exact (Fin.ext (of_decide_eq_true bit)).symm
  | narrow ss t ih =>
    apply ih _ _ proof
    have safe (zs : List Nat) (dd : Domains) (hc : Compatible f dd) : Compatible f (zs.foldl step dd) := by
      induction zs generalizing dd with
      | nil => exact hc
      | cons op rest tail => exact tail _ (restrict_valid f h dd hc _ _)
    exact safe _ _ valid
  | split v next ih =>
    have ok := List.all_eq_true.mp proof (f v) (by simp)
    simp only [valid v,Bool.not_true,Bool.false_or] at ok
    apply ih (f v) _ _ ok
    intro x
    by_cases eq : v=x
    · subst x; simp [Nat.testBit_two_pow]
    · rw [Vector.getElem_set_ne _ _ (fun ne => eq (Fin.ext ne))]; exact valid x

theorem base_rigid (f : V → V) (h : ∀ v w, edge v w → edge (f v) (f w)) : ∀ v,f v=v := by
  apply accepts_sound f h _ _ _ certified
  intro v
  simp only [Vector.getElem_replicate]
  exact (by decide : ∀ a : V, (8191:Nat).testBit a.val = true) (f v)

abbrev W := Option V

def relation : W → W → Prop
  | none, none => False
  | some _, none | none, some _ => True
  | some a, some b => edge a b

theorem relation_symm : ∀ a b, relation a b → relation b a := by
  have sym : ∀ v w : V, edge v w = edge w v := by decide
  rintro (_|a) (_|b) <;> simp [relation,sym]

theorem relation_irrefl : ∀ a, ¬relation a a := by
  have h : ∀ v : V, edge v v = false := by decide
  rintro (_|a) <;> simp [relation,h]

def graph : SimpleGraph W where
  Adj := relation
  symm := ⟨fun _ _ => relation_symm _ _⟩
  loopless := ⟨relation_irrefl⟩

theorem rigid (f : graph →g graph) : ∀ w, f w = w := by
  have apex : f none = none := by
    cases eq : f none with
    | none => rfl
    | some d =>
      have tri : ∀ a b c : V, edge a b → edge a c → ¬edge b c := by decide
      have alt (v w : V) (h : edge v w) :
          (f (some v)).isNone ≠ (f (some w)).isNone := by
        have hv := f.map_rel (show graph.Adj none (some v) from trivial)
        have hw := f.map_rel (show graph.Adj none (some w) from trivial)
        have ev := f.map_rel (show graph.Adj (some v) (some w) from h)
        rw [eq] at hv hw
        cases evv : f (some v) with
        | none =>
          cases eww : f (some w) with
          | none => rw [evv,eww] at ev; exact False.elim ev
          | some b => simp
        | some a =>
          cases eww : f (some w) with
          | none => simp
          | some b =>
            rw [evv] at hv; rw [eww] at hw; rw [evv,eww] at ev
            exact False.elim (tri d a b hv hw ev)
      have ab := alt 0 1 (by decide)
      have bc := alt 1 3 (by decide)
      have cd := alt 3 2 (by decide)
      have de := alt 2 9 (by decide)
      have ea := alt 9 0 (by decide)
      have odd : ∀ a b c d e : Bool, a≠b → b≠c → c≠d → d≠e → e≠a → False := by
        rintro (_|_) (_|_) (_|_) (_|_) (_|_) <;> decide
      exact False.elim (odd _ _ _ _ _ ab bc cd de ea)
  have existsImage (v : V) : ∃ a, f (some v) = some a := by
    rcases h : f (some v) with _|a
    · have e := f.map_rel (show graph.Adj none (some v) from trivial)
      rw [apex,h] at e; exact False.elim e
    · exact ⟨a,rfl⟩
  choose g hg using existsImage
  have fixed := base_rigid g (by
    intro v w e
    have he := f.map_rel (show graph.Adj (some v) (some w) from e)
    rwa [hg v,hg w] at he)
  rintro (_|v)
  · exact apex
  · rw [hg,fixed]

theorem triangles : ∀ v w, graph.Adj v w → ∃ z, graph.Adj v z ∧ graph.Adj w z := by
  have neighbors : ∀ v : V, ∃ a : V, edge v a := by decide
  rintro (_|v) (_|w) e
  · exact False.elim e
  · obtain ⟨z,hz⟩ := neighbors w; exact ⟨some z,trivial,hz⟩
  · obtain ⟨z,hz⟩ := neighbors v; exact ⟨some z,hz,trivial⟩
  · exact ⟨none,trivial,trivial⟩

theorem connected : graph.Connected := by
  have reach : ∀ v : W, graph.Reachable v none := by
    rintro (_|v)
    · exact SimpleGraph.Reachable.refl _
    · exact (show graph.Adj (some v) none from trivial).reachable
  exact ⟨fun v w => (reach v).trans (reach w).symm⟩

def root : W := some 0
def marked (j : Fin 6) : W := some (#[2,3,4,5,6,8] : Array V)[j.val]!
theorem separated : ∀ j, ¬graph.Adj root (marked j) := by
  change ∀ j : Fin 6, ¬edge 0 ((#[2,3,4,5,6,8] : Array V)[j.val]!); decide
theorem distinct : ∀ j, root ≠ marked j := by decide
theorem marked_injective : Function.Injective marked := by
  intro i j; exact (by decide : ∀ i j, marked i = marked j → i=j) i j

end BoundedHomCounts.Marker
end

section
namespace BoundedHomCounts

variable {W J R L : Type} (H : SimpleGraph W) (r : W) (mark : J → W)
    (parent : L → R) (label : L → J)

abbrev BlockVertex (R L W : Type) := (R ⊕ L) × W

def link : BlockVertex R L W → BlockVertex R L W → Prop
  | (.inl i,x), (.inl j,y) => i=j ∧ H.Adj x y
  | (.inr i,x), (.inr j,y) => i=j ∧ H.Adj x y
  | (.inl i,x), (.inr j,y) => i=parent j ∧ x=r ∧ y=mark (label j)
  | (.inr j,y), (.inl i,x) => i=parent j ∧ x=r ∧ y=mark (label j)

theorem link_symm : ∀ u v, link H r mark parent label u v → link H r mark parent label v u := by
  rintro ⟨i|i,x⟩ ⟨j|j,y⟩ h <;>
    first | exact ⟨h.1.symm,H.adj_symm h.2⟩ | exact h

theorem link_irrefl : ∀ u, ¬link H r mark parent label u u := by
  rintro ⟨i|i,x⟩ h <;> exact H.loopless.irrefl x h.2

def blocks : SimpleGraph (BlockVertex R L W) where
  Adj := link H r mark parent label
  symm := ⟨link_symm H r mark parent label⟩
  loopless := ⟨link_irrefl H r mark parent label⟩

def embed (b : R ⊕ L) : H →g blocks H r mark parent label where
  toFun v := (b,v)
  map_rel' {x y} e := by cases b <;> exact ⟨rfl,e⟩

theorem internal {b : R ⊕ L} {x y : W} :
    (blocks H r mark parent label).Adj (b,x) (b,y) ↔ H.Adj x y := by
  cases b <;> exact ⟨And.right, fun h => ⟨rfl,h⟩⟩

/-- A bridge joining two different blocks has no common neighbor. -/
theorem triangle_block {x y z : BlockVertex R L W}
    (e : link H r mark parent label x y) (f : link H r mark parent label x z)
    (g : link H r mark parent label y z) : x.1=y.1 := by
  rcases x with ⟨i|i,u⟩ <;> rcases y with ⟨j|j,v⟩ <;> rcases z with ⟨k|k,w⟩ <;>
    simp only [link,Sum.inl.injEq,Sum.inr.injEq] at *
  all_goals first | exact e.1 | obtain ⟨rfl,rfl,rfl⟩ := e
  all_goals simp_all
  all_goals first | obtain ⟨rfl,h⟩ := g; exact H.loopless.irrefl _ h | obtain ⟨rfl,h⟩ := f; exact H.loopless.irrefl _ h

variable {H r mark parent label}

theorem hom_block (tri : ∀ x y, H.Adj x y → ∃ z, H.Adj x z ∧ H.Adj y z)
    (conn : H.Preconnected) (f : H →g blocks H r mark parent label) (x : W) :
    (f x).1 = (f r).1 := by
  have agree {u v : W} (e : H.Adj u v) : (f u).1=(f v).1 := by
    obtain ⟨w,a,b⟩ := tri u v e
    exact triangle_block H r mark parent label (f.map_rel e) (f.map_rel a) (f.map_rel b)
  obtain ⟨p⟩ := conn x r
  induction p with
  | nil => rfl
  | cons e _ ih => exact (agree e).trans (ih f agree)

def blockCoord (f : H →g blocks H r mark parent label)
    (same : ∀ x, (f x).1=(f r).1) : H →g H where
  toFun x := (f x).2
  map_rel' {x y} e := by
    have a := f.map_rel e
    have ex : f x = ((f r).1,(f x).2) := Prod.ext (same x) rfl
    have ey : f y = ((f r).1,(f y).2) := Prod.ext (same y) rfl
    exact (internal H r mark parent label).mp (ex ▸ ey ▸ a)

def keyEquiv (tri : ∀ x y, H.Adj x y → ∃ z, H.Adj x z ∧ H.Adj y z)
    (conn : H.Preconnected) (rigid : ∀ f : H →g H, ∀ x, f x=x) :
    (H →g blocks H r mark parent label) ≃ (R ⊕ L) where
  toFun f := (f r).1
  invFun b := embed H r mark parent label b
  right_inv _ := rfl
  left_inv f := by
    have k := hom_block tri conn f
    apply DFunLike.ext
    intro x
    change ((f r).1,x) = f x
    exact Prod.ext (k x).symm (rigid (blockCoord f k) x).symm

variable (H r mark)
abbrev pattern {P : Type} (l : P → J) := blocks H r mark (fun _ : P => ()) l

variable {X P : Type} (l : P → J) (G : SimpleGraph X)

/-- Restriction to the central copy and to each labelled leaf is a bijection. -/
def armEquiv : (pattern H r mark l →g G) ≃
    Σ c : H →g G, ∀ i, {a : H →g G // G.Adj (c r) (a (mark (l i)))} where
  toFun f :=
    ⟨f.comp (embed H r mark _ l (.inl ())), fun i =>
      ⟨f.comp (embed H r mark _ l (.inr i)),
       f.map_rel (show (pattern H r mark l).Adj (.inl (),r) (.inr i,mark (l i)) from
         ⟨rfl,rfl,rfl⟩)⟩⟩
  invFun := fun ⟨c,a⟩ =>
    { toFun := fun p => match p.1 with
        | .inl _ => c p.2
        | .inr i => (a i).val p.2
      map_rel' := by
        rintro ⟨_|i,x⟩ ⟨_|j,y⟩ e
        · exact c.map_rel e.2
        · change G.Adj (c x) ((a j).val y)
          rw [e.2.1,e.2.2]; exact (a j).property
        · change G.Adj ((a i).val x) (c y)
          rw [e.2.1,e.2.2]; exact G.adj_symm (a i).property
        · obtain ⟨rfl,e⟩ := e
          exact (a _).val.map_rel e }
  left_inv f := by
    ext ⟨i|i,x⟩ <;> rfl
  right_inv := by
    rintro ⟨c,a⟩
    rfl

end BoundedHomCounts
end

section
namespace BoundedHomCounts

variable {W J : Type} (H : SimpleGraph W) (r : W) (mark : J → W)

def reading {X : Type} (G : SimpleGraph X) (c : H →g G) (j : J) :=
  Nat.card {a : H →g G // G.Adj (c r) (a (mark j))}

theorem count_pattern {P X : Type} [Fintype P] [Finite W] [Finite X] (l : P → J)
    (G : SimpleGraph X) [Fintype (H →g G)] :
    Nat.card (pattern H r mark l →g G) = ∑ c : H →g G, ∏ i, reading H r mark G c (l i) := by
  classical
  rw [Nat.card_congr (armEquiv H r mark l G),Nat.card_sigma]
  simp only [Nat.card_pi,reading]

variable {R : Type} (a : R → J → ℕ)
abbrev Leaves := Σ i : R, Σ j : J, Fin (a i j)
abbrev Host := BlockVertex R (Leaves a) W
abbrev host := blocks H r mark (fun p : Leaves a => p.1) (fun p => p.2.1)
abbrev unitMap (b : R ⊕ Leaves a) : H →g host H r mark a :=
  embed H r mark _ _ b

variable {H r mark a}
theorem reading_center (sep : ∀ j, ¬H.Adj r (mark j)) (inj : Function.Injective mark)
    (all : Function.Surjective (unitMap H r mark a)) (i : R) (j : J) :
    reading H r mark (host H r mark a) (unitMap H r mark a (.inl i)) j = a i j := by
  let maps := {f : H →g host H r mark a //
    (host H r mark a).Adj ((Sum.inl i),r) (f (mark j))}
  let arm (p : Fin (a i j)) : maps :=
    ⟨unitMap H r mark a (.inr ⟨i,j,p⟩),⟨rfl,rfl,rfl⟩⟩
  have one : Function.Injective arm := by
    intro p q e
    have t := congrArg (fun g : maps => (g.val r).1) e
    change Sum.inr (α:=R) (⟨i,j,p⟩ : Leaves a)=.inr ⟨i,j,q⟩ at t
    simpa using t
  have onto : Function.Surjective arm := by
    rintro ⟨g,eg⟩
    obtain ⟨b,rfl⟩ := all g
    rcases b with b|⟨b,k,p⟩
    · exact False.elim (sep j eg.2)
    · have e₁ : i=b := eg.1
      have e₂ : j=k := inj eg.2.2
      subst b; subst k
      exact ⟨p,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective arm ⟨one,onto⟩)).symm.trans (Nat.card_fin _)

theorem reading_leaf (sep : ∀ j, ¬H.Adj r (mark j)) (dist : ∀ j, r≠mark j)
    (all : Function.Surjective (unitMap H r mark a)) (p : Leaves a) (j : J) :
    reading H r mark (host H r mark a) (unitMap H r mark a (.inr p)) j = 0 := by
  apply Nat.card_eq_zero.mpr (Or.inl ?_)
  constructor
  rintro ⟨g,eg⟩
  obtain ⟨b,rfl⟩ := all g
  rcases b with b|q
  · exact dist _ eg.2.2
  · exact sep _ eg.2

theorem row_realization [Finite W] [Fintype R] [Fintype J] {P : Type} [Fintype P] [Nonempty P]
    (l : P → J)
    (tri : ∀ x y, H.Adj x y → ∃ z, H.Adj x z ∧ H.Adj y z)
    (conn : H.Preconnected) (rigid : ∀ f : H →g H, ∀ x, f x=x)
    (sep : ∀ j, ¬H.Adj r (mark j)) (dist : ∀ j, r≠mark j) (inj : Function.Injective mark)
    (a : R → J → ℕ) :
    Nat.card (pattern H r mark l →g host H r mark a) = ∑ i : R, ∏ p, a i (l p) := by
  classical
  let B := host H r mark a
  let E : (H →g B) ≃ (R ⊕ Leaves a) := keyEquiv tri conn rigid
  letI := Fintype.ofFinite (H →g B)
  let weight (b : R ⊕ Leaves a) := Sum.elim (fun i => ∏ p, a i (l p)) (fun _ => 0) b
  have onto : Function.Surjective (unitMap H r mark a) := E.symm.surjective
  rw [count_pattern]
  calc
    _ = ∑ b : R ⊕ Leaves a, weight b := by
      apply Fintype.sum_equiv E
      intro c
      obtain ⟨b,rfl⟩ := onto c
      cases b with
      | inl i => exact Finset.prod_congr rfl (fun p _ => reading_center sep inj onto i (l p))
      | inr p =>
        change (∏ q, reading H r mark B (unitMap H r mark a (.inr p)) (l q)) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary P)) (reading_leaf sep dist onto p _)
    _ = _ := by simp [Fintype.sum_sum_type,weight]

/-- One finite host realizes all the specified counts exactly when a finite
table of nonnegative integer rows realizes the corresponding monomial sums. -/
theorem spectrum [Finite W] [Fintype J] {K : Type} {P : K → Type}
    [∀ k, Fintype (P k)] [∀ k, Nonempty (P k)] (l : ∀ k, P k → J) (y : K → ℕ)
    (tri : ∀ x z, H.Adj x z → ∃ w, H.Adj x w ∧ H.Adj z w)
    (conn : H.Preconnected) (rigid : ∀ f : H →g H, ∀ x, f x=x)
    (sep : ∀ j, ¬H.Adj r (mark j)) (dist : ∀ j, r≠mark j) (inj : Function.Injective mark) :
    (∃ (X : Type) (_ : Finite X) (G : SimpleGraph X), ∀ k, Nat.card (pattern H r mark (l k) →g G)=y k) ↔
    (∃ (R : Type) (_ : Fintype R) (a : R → J → ℕ), ∀ k, (∑ i, ∏ p, a i (l k p))=y k) := by
  constructor
  · rintro ⟨X,hX,G,h⟩
    letI := Fintype.ofFinite (H →g G)
    exact ⟨H →g G,inferInstance,reading H r mark G,fun k => (count_pattern H r mark (l k) G).symm.trans (h k)⟩
  · rintro ⟨R,hR,a,h⟩
    exact ⟨Host (W:=W) a,inferInstance,host H r mark a,fun k =>
      (row_realization (l k) tri conn rigid sep dist inj a).trans (h k)⟩

end BoundedHomCounts
end

section
namespace BoundedHomCounts.Quadratic

def words : Fin 11 → List (Fin 6) :=
  ![[0],[1],[0,1],[0,2],[1,2],[2],[0,3],[1,3],[1,4],[0,5],[2,3,4,4,5]]
abbrev Arms (k : Fin 11) := Fin (words k).length
def positions (k : Fin 11) (p : Arms k) : Fin 6 := (words k).get p

theorem arms_nonempty (k : Fin 11) : Nonempty (Arms k) := by
  have bound : ∀ j : Fin 11, 0 < (words j).length := by decide
  exact ⟨⟨0,bound k⟩⟩

end BoundedHomCounts.Quadratic
end

section
namespace BoundedHomCounts.Quadratic

open Marker

abbrev fixedPattern (k : Fin 11) := pattern graph root marked (positions k)

theorem fixed_spectrum {K : Type} (selected : K → Fin 11) (y : K → ℕ) :
    (∃ (X : Type) (_ : Finite X) (G : SimpleGraph X), ∀ k, Nat.card (fixedPattern (selected k) →g G)=y k) ↔
    (∃ (R : Type) (_ : Fintype R) (u : R → Fin 6 → ℕ), ∀ k,
      (∑ i, ∏ p, u i (positions (selected k) p))=y k) := by
  letI (k : K) : Nonempty (Arms (selected k)) := arms_nonempty _
  exact spectrum (fun k => positions (selected k)) y triangles connected.preconnected rigid separated distinct marked_injective

end BoundedHomCounts.Quadratic
end

section
namespace BoundedHomCounts.ConnectedRealization

variable {V : Type} (G : SimpleGraph V) (A : V→Prop)

def touched : Option V → Option V → Prop
  | none,none => False
  | none,some w | some w,none => A w
  | some x,some y => G.Adj x y
theorem touch_symm : ∀ x y,touched G A x y → touched G A y x := by
  rintro (_|x) (_|y) e <;> first | exact e | exact G.adj_symm e
theorem touch_simple : ∀ x,¬touched G A x x := by
  rintro (_|x); exact id; exact G.loopless.irrefl _
def spike : SimpleGraph (Option V) where
  Adj := touched G A
  symm := ⟨touch_symm G A⟩
  loopless := ⟨touch_simple G A⟩
def lift : G →g spike G A where
  toFun := some
  map_rel' := fun h => h

theorem spike_connected (reach : ∀ x,∃ c,A c ∧ G.Reachable x c) : (spike G A).Connected := by
  have toRoot : ∀ x,(spike G A).Reachable x none := by
    rintro (_|x)
    · exact .refl _
    · obtain ⟨c,anchor,path⟩ := reach x
      exact (path.map (lift G A)).trans ((show (spike G A).Adj (some c) none from anchor).reachable)
  exact ⟨fun x y => (toRoot x).trans (toRoot y).symm⟩

def spike_equiv {W : Type} (K : SimpleGraph W)
    (cover : ∀ x,∃ y z,K.Adj x y ∧ K.Adj x z ∧ K.Adj y z)
    (independent : ∀ a b,A a → A b → ¬G.Adj a b) : (K →g G) ≃ (K →g spike G A) := by
  apply Equiv.ofBijective (fun f => (lift G A).comp f)
  constructor
  · intro f g e; apply DFunLike.ext; intro x
    exact Option.some.inj (congrArg (fun q : K →g spike G A => q x) e)
  · intro f
    have stays (x : W) : ∃ a : V, f x=some a := by
      cases h : f x with
      | some a => exact ⟨a,rfl⟩
      | none =>
        obtain ⟨y,z,xy,xz,yz⟩ := cover x
        have e₁ := f.map_rel xy; have e₂ := f.map_rel xz; have e₃ := f.map_rel yz
        rw [h] at e₁ e₂
        cases hy : f y with
        | none => rw [hy] at e₁; exact False.elim e₁
        | some a =>
          cases hz : f z with
          | none => rw [hz] at e₂; exact False.elim e₂
          | some b => rw [hy] at e₁; rw [hz] at e₂; rw [hy,hz] at e₃; exact False.elim (independent _ _ e₁ e₂ e₃)
    choose g hg using stays
    refine ⟨{ toFun := g,map_rel' := ?_ },?_⟩
    · intro x y e
      have h := f.map_rel e; rwa [hg x,hg y] at h
    · exact DFunLike.ext _ _ (fun x => (hg x).symm)

open Marker
variable {R : Type} (a : R→Fin 6→ℕ)
def anchor : Host (W:=W) a → Prop
  | (.inl _,w) => w=none
  | (.inr _,_) => False
abbrev joined := spike (host graph root marked a) (anchor a)

theorem anchor_independent : ∀ x y, anchor a x → anchor a y → ¬(host graph root marked a).Adj x y := by
  rintro ⟨i|i,x⟩ ⟨j|j,y⟩ h g
  · change x=none at h; change y=none at g
    subst x; subst y
    exact fun e => graph.loopless.irrefl _ e.2
  all_goals first | exact False.elim h | exact False.elim g

theorem joined_connected : (joined a).Connected := by
  apply spike_connected
  let G := host graph root marked a
  have inside (k : R ⊕ Leaves a) (x y : W) : G.Reachable (k,x) (k,y) :=
    (connected.preconnected x y).map (unitMap graph root marked a k)
  rintro ⟨i|⟨i,j,p⟩,w⟩
  · exact ⟨(.inl i,none),rfl,inside _ _ _⟩
  · let b : R ⊕ Leaves a := .inr ⟨i,j,p⟩
    have bridge : G.Adj (b,marked j) (.inl i,root) := ⟨rfl,rfl,rfl⟩
    exact ⟨(.inl i,none),rfl,((inside b w (marked j)).trans bridge.reachable).trans (inside _ _ _)⟩

theorem covered (w : W) : ∃ y z,graph.Adj w y ∧ graph.Adj w z ∧ graph.Adj y z := by
  rcases w with _|v
  · exact ⟨some 0,some 1,trivial,trivial,(by decide : edge 0 1 = true)⟩
  · obtain ⟨w,e⟩ := (by decide : ∀ i : Marker.V,∃ b : Marker.V,edge i b) v
    exact ⟨none,some w,trivial,e,trivial⟩

theorem preserves {P : Type} (l : P → Fin 6) :
    Nat.card (pattern graph root marked l →g joined a)=Nat.card (pattern graph root marked l →g host graph root marked a) := by
  apply (Nat.card_congr (spike_equiv _ _ _ ?_ (anchor_independent a))).symm
  rintro ⟨b,w⟩
  obtain ⟨y,z,wy,wz,yz⟩ := covered w
  let E := embed graph root marked (fun _ : P => ()) l b
  exact ⟨E y,E z,E.map_rel wy,E.map_rel wz,E.map_rel yz⟩

end BoundedHomCounts.ConnectedRealization
end

section
namespace BoundedHomCounts.ConnectedRealization
open Marker Quadratic

/-- A subgraph embedding into the ancestor closure of a forest of height d.
A node is a nonempty word. Its parent deletes its last letter. Restricting
to the prefixes of the finitely many vertex words gives a finite forest. -/
def TreeDepthAtMost {X : Type} (G : SimpleGraph X) (d : ℕ) :=
  ∃ (A : Type) (_ : Finite A) (word : X → List A), Function.Injective word ∧
    (∀ x, 0<(word x).length ∧ (word x).length≤d) ∧
    ∀ x y,G.Adj x y → (word x <+: word y) ∨ (word y <+: word x)

def rank : W → ℕ | none => 0 | some v => v.val+1

theorem rank_inj : Function.Injective rank := by
  rintro (_|x) (_|y) h
  · rfl
  · change 0=y.val+1 at h; omega
  · change x.val+1=0 at h; omega
  · exact congrArg some (Fin.ext (Nat.add_right_cancel h))
theorem rank_le (w : W) : rank w≤13 := by
  rcases w with _|x
  · decide
  · exact x.isLt

variable {R : Type} (a : R→Fin 6→ℕ)
abbrev Letter := Option (R ⊕ Leaves a)
def address : Option (Host (W:=W) a) → List (Letter a)
  | none => [none]
  | some (.inl i,w) => [none,some (.inl i)] ++ List.replicate (rank w) none
  | some (.inr p,w) => [none,some (.inl p.1)] ++ List.replicate 13 none ++ [some (.inr p)] ++ List.replicate (rank w) none

theorem unique_address : Function.Injective (address a) := by
  intro x y eq
  have tags := congrArg (List.filterMap id) eq
  have length := congrArg List.length eq
  rcases x with _|⟨i|p,w⟩ <;> rcases y with _|⟨j|q,z⟩ <;>
    simp [address,List.filterMap_replicate] at tags length ⊢
  · exact ⟨tags,rank_inj length⟩
  · exact ⟨tags.2,rank_inj length⟩

theorem word_length (x : Option (Host (W:=W) a)) :
    0<(address a x).length ∧ (address a x).length≤29 := by
  rcases x with _|⟨i|p,w⟩
  · change 0<1 ∧ 1≤29; decide
  all_goals have le := rank_le w; simp [address]; omega

theorem pad_prefix {A : Type} (b : List A) (x : A) {m n : ℕ} (le : m≤n) :
    b ++ List.replicate m x <+: b ++ List.replicate n x := by
  refine ⟨List.replicate (n-m) x,?_⟩
  rw [List.append_assoc,← List.replicate_add,Nat.add_sub_of_le le]

theorem central_prefix (p : Leaves a) (w z : W) :
    address a (some (.inl p.1,w)) <+: address a (some (.inr p,z)) := by
  exact (pad_prefix ([none,some (.inl p.1)] : List (Letter a)) none (rank_le w)).trans
    ((List.prefix_append _ ([some (.inr p)] : List (Letter a))).trans (List.prefix_append _ (List.replicate (rank z) none)))

theorem key_prefix (b : R ⊕ Leaves a) (w z : W) (le : rank w≤rank z) :
    address a (some (b,w)) <+: address a (some (b,z)) := by
  cases b <;> exact pad_prefix _ _ le

theorem bounded_depth [Fintype R] : TreeDepthAtMost (joined a) 29 := by
  refine ⟨Letter a,inferInstance,address a,unique_address a,word_length a,?_⟩
  have root_before (x : Option (Host (W:=W) a)) : address a none <+: address a x := by
    rcases x with _|⟨i|p,w⟩ <;> simp [address]
  have same (b : R ⊕ Leaves a) (w z : W) :
      (address a (some (b,w)) <+: address a (some (b,z))) ∨
      (address a (some (b,z)) <+: address a (some (b,w))) :=
    (le_total (rank w) (rank z)).imp (key_prefix a b w z) (key_prefix a b z w)
  rintro (_|⟨i|p,w⟩) (_|⟨j|q,z⟩) e
  all_goals first | exact Or.inl (root_before _) | exact Or.inr (root_before _) | skip
  · change i=j ∧ _ at e; obtain ⟨rfl,_⟩ := e; exact same _ _ _
  · obtain ⟨e,_,_⟩ := e; subst i; exact Or.inl (central_prefix a _ _ _)
  · obtain ⟨e,_,_⟩ := e; subst j; exact Or.inr (central_prefix a _ _ _)
  · change p=q ∧ _ at e; obtain ⟨rfl,_⟩ := e; exact same _ _ _

/-- All projected binary inputs have the same feasible vectors when hosts
are required to be connected with treedepth at most twenty-nine. -/
theorem connected_depth29 {K : Type} (selected : K → Fin 11) (y : K → ℕ) :
    (∃ (X : Type) (_ : Finite X) (G : SimpleGraph X), ∀ k,Nat.card (fixedPattern (selected k) →g G)=y k) ↔
    (∃ (X : Type) (_ : Finite X) (G : SimpleGraph X), G.Connected ∧ TreeDepthAtMost G 29 ∧
      ∀ k,Nat.card (fixedPattern (selected k) →g G)=y k) := by
  constructor
  · intro yes
    obtain ⟨R,_,a,rep⟩ := (fixed_spectrum selected y).mp yes
    refine ⟨_,inferInstance,joined a,joined_connected a,bounded_depth a,fun k => ?_⟩
    letI := arms_nonempty (selected k)
    exact (preserves a (positions (selected k))).trans
      ((row_realization (positions (selected k)) triangles connected.preconnected rigid separated distinct marked_injective a).trans (rep k))
  · rintro ⟨X,fin,G,_,_,h⟩; exact ⟨X,fin,G,h⟩

end BoundedHomCounts.ConnectedRealization
end
