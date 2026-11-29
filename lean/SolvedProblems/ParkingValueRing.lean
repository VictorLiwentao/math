module

public import SolvedProblems.ParkingCounts
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section
namespace Parking
open Finset
abbrev Values := ℤ × GaussianInt

/-- Simultaneous evaluation at -9 and -9+i, with one factor 45 per
preference value. Each table is checked against the exact recurrence. -/
def denom : Values := (45,45)
def numer : Values := (-9,⟨-9,1⟩)


end Parking
