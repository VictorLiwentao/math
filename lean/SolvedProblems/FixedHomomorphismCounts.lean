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
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
noncomputable section

section
namespace HomCounts.Marker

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

end HomCounts.Marker
end

section
namespace HomCounts.Marker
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

end HomCounts.Marker
end

section
namespace HomCounts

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

end HomCounts
end

section
namespace HomCounts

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

end HomCounts
end

section
namespace HomCounts.Quadratic

def words : Fin 11 → List (Fin 6) :=
  ![[0],[1],[0,1],[0,2],[1,2],[2],[0,3],[1,3],[1,4],[0,5],[2,3,4,4,5]]
abbrev Arms (k : Fin 11) := Fin (words k).length
def positions (k : Fin 11) (p : Arms k) : Fin 6 := (words k).get p

theorem arms_nonempty (k : Fin 11) : Nonempty (Arms k) := by
  have bound : ∀ j : Fin 11, 0 < (words j).length := by decide
  exact ⟨⟨0,bound k⟩⟩

def terms (u : Fin 6 → ℕ) : Fin 11 → ℕ :=
  ![u 0,u 1,u 0*u 1,u 0*u 2,u 1*u 2,u 2,u 0*u 3,u 1*u 3,u 1*u 4,u 0*u 5,u 2*u 3*(u 4)^2*u 5]
def target (a b c : ℕ) : Fin 11 → ℕ := ![1,1,0,a,1,a+1,1,b,1,1,c]

theorem eval_words (u : Fin 6 → ℕ) (k : Fin 11) : (∏ p, u (positions k p)) = terms u k := by
  change (∏ p : Fin (words k).length, u ((words k)[p.val])) = _
  rw [← Fin.prod_ofFn,List.ofFn_getElem_eq_map]
  fin_cases k <;> simp [words,terms] <;> ring

theorem single_selector {R : Type} [Fintype R] [DecidableEq R] (f : R → ℕ) (s : ∑ i, f i = 1) :
    ∃ i, ∀ j, f j = if j=i then 1 else 0 := by
  obtain ⟨i,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ i, f i)≠0 by omega)
  have hle := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => Nat.zero_le (f j)) (Finset.mem_univ i)
  have hi : f i = 1 := by omega
  refine ⟨i,fun j => ?_⟩
  by_cases e : j=i
  · simpa [e] using hi
  · have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=f)
        (show ({j,i}:Finset R) ⊆ Finset.univ from Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    simpa [e,hi,s] using bound

theorem from_table {R : Type} [Fintype R] (u : R → Fin 6 → ℕ) (a b c : ℕ)
    (h : ∀ k, (∑ j,terms (u j) k)=target a b c k) : ∃ x y, a*x^2+b*y=c := by
  classical
  have hp : (∑ t, u t 0)=1 := h 0
  have hq : (∑ t, u t 1)=1 := h 1
  obtain ⟨P,p⟩ := single_selector _ hp
  obtain ⟨Q,q⟩ := single_selector _ hq
  have select {j : Fin 6} (g : R → ℕ) (i : R) (s : ∀ t, u t j = if t=i then 1 else 0) :
      (∑ t, u t j*g t)=g i := by simp [s,ite_mul]
  have pq : (∑ t,u t 0*u t 1)=0 := h 2
  rw [select _ _ p,q] at pq
  have ne : P≠Q := by intro eq; simp [eq] at pq
  have A : (∑ t,u t 2)=a+1 := h 5
  have ap : u P 2=a := (select _ _ p).symm.trans (h 3)
  have aq : u Q 2=1 := (select _ _ q).symm.trans (h 4)
  have bp : u P 3=1 := (select _ _ p).symm.trans (h 6)
  have bq : u Q 3=b := (select _ _ q).symm.trans (h 7)
  have xq : u Q 4=1 := (select _ _ q).symm.trans (h 8)
  have yp : u P 5=1 := (select _ _ p).symm.trans (h 9)
  have outside (t : R) (ep : t≠P) (eq : t≠Q) : u t 2=0 := by
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t => u t 2)
        (show ({t,P,Q}:Finset R) ⊆ Finset.univ from Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    simp [ep,eq,ne,ap,aq,A] at bound
    omega
  refine ⟨u P 4,u Q 5,?_⟩
  have last := h 10
  change (∑ t, u t 2*u t 3*(u t 4)^2*u t 5)=c at last
  rw [← last]
  calc
    _ = ∑ t : R, ((if t=P then a*(u P 4)^2 else 0) + (if t=Q then b*(u Q 5) else 0)) := by
      simp [Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ep : t=P
      · subst t; simp [ne,ap,bp,yp]
      by_cases eq : t=Q
      · subst t; simp [ne.symm,aq,bq,xq]
      · simp [ep,eq,outside t ep eq]

def witness (a b x y : ℕ) : Fin 2 → Fin 6 → ℕ :=
  ![![1,0,a,1,x,1],![0,1,1,b,1,y]]

theorem quadratic_table (a b c : ℕ) :
    (∃ (R : Type) (_ : Fintype R) (u : R → Fin 6 → ℕ), ∀ k : Fin 11,
      (∑ i, ∏ p, u i (positions k p)) = target a b c k) ↔ ∃ x y, a*x^2+b*y=c := by
  constructor
  · rintro ⟨R,_,u,h⟩
    exact from_table u a b c (by simpa only [eval_words] using h)
  · rintro ⟨x,y,eq⟩
    refine ⟨Fin 2,inferInstance,witness a b x y,?_⟩
    intro k
    rw [Fin.sum_univ_two,eval_words,eval_words]
    fin_cases k <;> simp [terms,target,witness,eq] <;> omega

end HomCounts.Quadratic
end

section
namespace HomCounts.Compression

open Finset
variable {I K : Type} [Fintype I]

def total (v : I → K → ℕ) (m : I → ℕ) := ∑ i, m i • v i
def support (m : I → ℕ) := univ.filter (fun i => m i ≠ 0)
theorem supported (m : I → ℕ) (i : I) : i ∈ support m ↔ m i ≠ 0 := by simp [support]

def bump [DecidableEq I] (m : I → ℕ) (A : Finset I) (d : ℕ) (i : I) :=
  m i + if i∈A then d else 0

theorem total_bump [DecidableEq I] (v : I → K → ℕ) (m : I → ℕ) (A : Finset I) (d : ℕ) :
    total v (bump m A d) = total v m + d • ∑ i∈A, v i := by
  simp [total,bump,add_smul,ite_smul,Finset.sum_add_distrib,Finset.smul_sum]

theorem subset_from_minimal (v : I → K → ℕ) (m : I → ℕ)
    (minimal : ∀ n, total v n=total v m → (support m).card≤(support n).card)
    (A B : Finset I) (a : A ⊆ support m) (b : B ⊆ support m)
    (same : ∑ i∈A,v i = ∑ i∈B,v i) : A ⊆ B := by
  classical
  intro i hi
  by_contra hb
  let U := A \ B
  let V := B \ A
  have su : U.Nonempty := ⟨i,mem_sdiff.mpr ⟨hi,hb⟩⟩
  obtain ⟨p,hp,lower⟩ := U.exists_min_image m su
  let base (x : I) := if x∈U then m x-m p else m x
  have original : bump base U (m p)=m := by
    funext x
    by_cases hx : x∈U
    · simp [bump,base,hx,Nat.sub_add_cancel (lower x hx)]
    · simp [bump,base,hx]
  have eq : ∑ x∈U,v x = ∑ x∈V,v x := sum_sdiff_eq_sum_sdiff_iff.mpr same
  have counts : total v (bump base V (m p))=total v m := by
    calc
      _ = total v (bump base U (m p)) := by rw [total_bump,total_bump,eq]
      _ = _ := congrArg (total v) original
  have hs : support (bump base V (m p)) ⊂ support m := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro x hx
      rw [supported] at hx ⊢
      by_cases hv : x∈V
      · exact (supported m x).mp (b (mem_sdiff.mp hv).1)
      · intro ex; exact hx (by simp [bump,base,hv,ex])
    · intro e
      have hm := a (mem_sdiff.mp hp).1
      rw [← e,supported] at hm
      have hn : p∉V := fun hv => (mem_sdiff.mp hp).2 (mem_sdiff.mp hv).1
      exact hm (by simp [bump,base,hp,hn])
  exact (Nat.not_le_of_lt (card_lt_card hs)) (minimal _ counts)

theorem sparse (v : I → K → ℕ) (w : I → ℕ) :
    ∃ m : I → ℕ, total v m=total v w ∧ ∀ A ⊆ support m, ∀ B ⊆ support m,
      (∑ i∈A,v i) = (∑ i∈B,v i) → A=B := by
  classical
  let P (s : ℕ) := ∃ m : I → ℕ, total v m=total v w ∧ (support m).card=s
  have ex : ∃ s,P s := ⟨_,w,rfl,rfl⟩
  obtain ⟨m,eq,card⟩ := Nat.find_spec ex
  have minimal (n : I → ℕ) (hn : total v n=total v m) : (support m).card≤(support n).card := by
    rw [card]
    exact Nat.find_min' ex ⟨n,hn.trans eq,rfl⟩
  refine ⟨m,eq,fun A ha B hb h => ?_⟩
  exact Finset.Subset.antisymm (subset_from_minimal v m minimal A B ha hb h)
    (subset_from_minimal v m minimal B A hb ha h.symm)

theorem total_at (v : I → K → ℕ) (m : I → ℕ) (k : K) :
    total v m k = ∑ i,m i*v i k := by simp [total,Finset.sum_apply]

/-- The subset sums of a minimum-support representation are distinct and
fit coordinatewise inside the observed target, even after projection. -/
theorem certificate_bound [Fintype K] (v : I → K → ℕ) (w : I → ℕ) (M : ℕ)
    (bound : ∀ k, total v w k≤M) :
    ∃ m : I → ℕ, total v m=total v w ∧ 2^(support m).card ≤ (M+1)^Fintype.card K ∧
      ∀ i∈support m, m i≤M := by
  classical
  obtain ⟨m,tot,inj⟩ := sparse v w
  let s := support m
  have bounded (A : Finset I) (hA : A ⊆ s) (k : K) : (∑ i∈A,v i k) ≤ M := by
    calc
      _ ≤ ∑ i∈A,m i*v i k := by
        apply sum_le_sum
        intro i hi
        have pos := Nat.pos_of_ne_zero ((supported _ _).mp (hA hi))
        simpa only [one_mul] using Nat.mul_le_mul_right (v i k) (show 1 ≤ m i from pos)
      _ ≤ ∑ i,m i*v i k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = total v w k := (total_at v m k).symm.trans (congrFun tot k)
      _ ≤ M := bound k
  let encode (A : s.powerset) (k : K) : Fin (M+1) :=
    ⟨∑ i∈A.val,v i k,Nat.lt_succ_of_le (bounded A.val (mem_powerset.mp A.property) k)⟩
  have one : Function.Injective encode := by
    intro A B eq
    apply Subtype.ext
    apply inj _ (mem_powerset.mp A.property) _ (mem_powerset.mp B.property)
    funext k
    simpa [encode,Finset.sum_apply] using congrArg Fin.val (congrFun eq k)
  have cards := Fintype.card_le_of_injective _ one
  simp only [Fintype.card_coe,Finset.card_powerset,Fintype.card_fun,Fintype.card_fin] at cards
  refine ⟨m,tot,cards,?_⟩
  intro i hi
  have nz : ∃ k, v i k≠0 := by
    by_contra! zero
    have eq : ∑ t∈({i}:Finset I),v t = ∑ t∈(∅:Finset I),v t := by
      simp; funext k; exact zero k
    have impossible := inj {i} (singleton_subset_iff.mpr hi) ∅ (empty_subset _) eq
    simpa using impossible
  obtain ⟨k,hk⟩ := nz
  have p := single_le_sum (fun j (_ : j∈univ) => Nat.zero_le (m j*v j k)) (mem_univ i)
  have lower : m i ≤ m i*v i k := by
    simpa using Nat.mul_le_mul_left (m i) (show 1≤v i k from Nat.pos_of_ne_zero hk)
  exact (lower.trans p).trans (by rw [← total_at,tot]; exact bound k)

end HomCounts.Compression
end

section
namespace HomCounts.Compression
open Finset

theorem clip_product {P : Type} [Fintype P] (f : P → ℕ) (M : ℕ) (b : (∏ p,f p) ≤ M) :
    (∏ p,min (f p) M) = ∏ p,f p := by
  classical
  by_cases eq : (∏ p,f p)=0
  · obtain ⟨j,hj,hz⟩ := prod_eq_zero_iff.mp eq
    rw [eq]; exact prod_eq_zero hj (by simp [hz])
  · apply prod_congr rfl
    intro i hi
    apply min_eq_left
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero eq) (dvd_prod_of_mem f hi)).trans b

theorem log_rows {t M k : ℕ} (bound : 2^t≤(M+1)^k) :
    t≤((M+1).log2+1)*k := by
  have top : M+1 ≤ 2^((M+1).log2+1) :=
    ((Nat.log2_lt (Nat.succ_ne_zero M)).mp (Nat.lt_succ_self _)).le
  have p := bound.trans (Nat.pow_le_pow_left top k)
  rwa [← Nat.pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2)] at p

/-- A certificate of at most k times the target bit length rows. Each
multiplicity and each input coordinate belongs to {0,...,M}. -/
theorem bounded_table {I J K : Type} [Fintype I] [Fintype K]
    {P : K → Type} [∀ k, Fintype (P k)]
    (l : ∀ k,P k→J) (u : I→J→ℕ) (y : K→ℕ) (M : ℕ)
    (rep : ∀ k, (∑ i,∏ p,u i (l k p))=y k) (bound : ∀ k,y k≤M) :
    ∃ (T : Type) (_ : Fintype T) (m : T→Fin (M+1)) (a : T→J→Fin (M+1)),
      Fintype.card T≤((M+1).log2+1)*Fintype.card K ∧
      ∀ k, (∑ i,(m i : ℕ)*∏ p,(a i (l k p) : ℕ))=y k := by
  classical
  let v (i : I) (k : K) := ∏ p,u i (l k p)
  have original (k : K) : total v (fun _ => 1) k = y k := by simpa [total_at,v] using rep k
  obtain ⟨m,tot,small,mBound⟩ := certificate_bound v (fun _ => 1) M (fun k => (original k).le.trans (bound k))
  let T := ↥(support m)
  let a (i : T) (j : J) : Fin (M+1) := ⟨min (u i j) M,Nat.lt_succ_of_le (min_le_right _ _)⟩
  let mul (i : T) : Fin (M+1) := ⟨m i,Nat.lt_succ_of_le (mBound _ i.property)⟩
  have clip (i : T) (k : K) : (∏ p,(a i (l k p) : ℕ))=v i k := by
    apply clip_product
    have single := single_le_sum (fun j (_ : j∈univ) => Nat.zero_le (v j k)) (mem_univ (i:I))
    exact single.trans ((rep k).le.trans (bound k))
  refine ⟨T,inferInstance,mul,a,by simpa [T] using log_rows small,?_⟩
  intro k
  simp_rw [clip]
  change (∑ i : T, m i*v i k)=y k
  calc
    _ = ∑ i∈support m,m i*v i k := Finset.sum_coe_sort _ _
    _ = ∑ i,m i*v i k := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have z : m i=0 := not_not.mp (fun h => hi ((supported m i).mpr h))
      simp [z]
    _ = _ := (total_at v m k).symm.trans ((congrFun tot k).trans (original k))

end HomCounts.Compression
end

section
namespace HomCounts.Quadratic

open Marker

abbrev fixedPattern (k : Fin 11) := pattern graph root marked (positions k)

theorem fixed_spectrum {K : Type} (selected : K → Fin 11) (y : K → ℕ) :
    (∃ (X : Type) (_ : Finite X) (G : SimpleGraph X), ∀ k, Nat.card (fixedPattern (selected k) →g G)=y k) ↔
    (∃ (R : Type) (_ : Fintype R) (u : R → Fin 6 → ℕ), ∀ k,
      (∑ i, ∏ p, u i (positions (selected k) p))=y k) := by
  letI (k : K) : Nonempty (Arms (selected k)) := arms_nonempty _
  exact spectrum (fun k => positions (selected k)) y triangles connected.preconnected rigid separated distinct marked_injective

theorem quadratic_reduction (a b c : ℕ) :
    (∃ (X : Type) (_ : Finite X) (G : SimpleGraph X), ∀ k : Fin 11,
      Nat.card (fixedPattern k →g G)=target a b c k) ↔ ∃ x y, a*x^2+b*y=c :=
  (fixed_spectrum id _).trans (quadratic_table a b c)

theorem pattern_connected (k : Fin 11) : (fixedPattern k).Connected := by
  let l := positions k
  let E (b : Unit ⊕ Arms k) := embed graph root marked (fun _ : Arms k => ()) l b
  have path (b : Unit ⊕ Arms k) (x y : W) :
      (fixedPattern k).Reachable (b,x) (b,y) := (connected.preconnected x y).map (E b)
  have reach (v : BlockVertex Unit (Arms k) W) : (fixedPattern k).Reachable (.inl (),root) v := by
    rcases v with ⟨_|i,x⟩
    · exact path _ _ _
    · have e : (fixedPattern k).Adj (.inl (),root) (.inr i,marked (l i)) := ⟨rfl,rfl,rfl⟩
      exact e.reachable.trans (path _ _ _)
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem pattern_size (k : Fin 11) : Fintype.card (BlockVertex Unit (Arms k) W) ≤ 84 := by
  change Fintype.card ((Unit ⊕ Fin (words k).length) × Option (Fin 13)) ≤ 84
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Fintype.card_unit,
    Fintype.card_fin,Fintype.card_fin]
  exact (by decide : ∀ i : Fin 11, (1 + (words i).length) * (13 + 1) ≤ 84) k

end HomCounts.Quadratic
end

section
namespace HomCounts.Quadratic

/-- Every projected input has a small certificate, and every such
certificate reconstructs an actual finite simple graph. -/
theorem short_certificate {K : Type} [Fintype K] (selected : K → Fin 11) (y : K → ℕ)
    (M : ℕ) (bound : ∀ k, y k≤M) :
    (∃ (X : Type) (_ : Finite X) (G : SimpleGraph X), ∀ k, Nat.card (fixedPattern (selected k) →g G)=y k) ↔
    (∃ (T : Type) (_ : Fintype T) (m : T→Fin (M+1)) (u : T→Fin 6→Fin (M+1)),
      Fintype.card T≤((M+1).log2+1)*Fintype.card K ∧
      ∀ k, (∑ i,(m i : ℕ)*∏ p,(u i (positions (selected k) p) : ℕ))=y k) := by
  rw [fixed_spectrum]
  constructor
  · rintro ⟨R,_,u,rep⟩
    exact Compression.bounded_table (fun k => positions (selected k)) u y M rep bound
  · rintro ⟨T,_,m,u,_,cert⟩
    let R := Σ t : T, Fin (m t)
    refine ⟨R,inferInstance,fun (z : R) j => (u z.1 j : ℕ),fun k => ?_⟩
    rw [Fintype.sum_sigma]
    simpa using cert k

end HomCounts.Quadratic
end
