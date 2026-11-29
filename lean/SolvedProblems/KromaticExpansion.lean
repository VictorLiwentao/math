module

public import SolvedProblems.KromaticTransport
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace KromaticBridge
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- The five terms in edge addition/deletion-contraction. If there is
a shared color, it belongs to a new universal vertex of weight two.
The two bits record whether each original endpoint remains in the
pure-colored graph. Otherwise one has the plain edge-added graph. -/
noncomputable def term {m} (p : Fin m → Atom A B) : Fin 5 := by
  classical
  exact if ∃ i, p i=.both then
    if full p then
      if ∀ y : B, ∃ i, y∈(p i).right then 1 else 2
    else if ∀ y : B, ∃ i, y∈(p i).right then 3 else 4
  else 0

theorem term_preserved {m} (e : A≃A) (p : Fin m→Atom A B) : term (transfer e p) = term p := by
  classical
  by_cases f : full p
  · simp [transfer,f]
  · simp [transfer,f,term,full_renamed,Atom.rename_b,Atom.rename_r]

abbrev TermPalette (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) {m} (w : Fin m→ℕ) (i : Fin 5) :=
  {p : Palettes G H u v w // term p.val=i}

theorem match_terms (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B)
    (e : A≃A) (del : ∀ x≠u, ∀ y≠u, G.Adj (e x) (e y) ↔ G.Adj x y) {m} (w : Fin m→ℕ) (i : Fin 5) :
    Nat.card (TermPalette G H u v w i) = Nat.card (TermPalette G H (e u) v w i) := by
  let h := matchPalettes G H u v e del w
  apply Nat.card_congr (Equiv.subtypeEquiv h _)
  intro p
  change term p.val=i ↔ term (transfer e p.val)=i
  rw [term_preserved]

theorem five_terms [Finite A] [Finite B] (G : SimpleGraph A) (H : SimpleGraph B)
    (u : A) (v : B) {m} (w : Fin m→ℕ) :
    kromatic (nearGraph G H u v) w = ∑ i : Fin 5, Nat.card (TermPalette G H u v w i) := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  let e := paletteEquiv G H u v w
  letI : Finite (Palettes G H u v w) := Finite.of_equiv _ e
  rw [← Nat.card_sigma]
  exact Nat.card_congr (e.trans (Equiv.sigmaFiberEquiv (fun p : Palettes G H u v w => term p.val)).symm)

end KromaticBridge
