module

public import SolvedProblems.SeriesParallelColor
public import SolvedProblems.SeriesParallelObstruction
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace SeriesParallelWitness

abbrev Site (k : ℕ) := Fin 3 × Fin (k+1)

/-- The final arm position is the core vertex itself. A cross-arm relation
ends at the upper core vertex, with all positions in the lower arm below it. -/
def relation {k : ℕ} (top : Bool) (v w : Site k) : Prop :=
  (v.1 = w.1 ∧ v.2 ≤ w.2) ∨ (w.2 = Fin.last k ∧
    if top then v.1 < 2 ∧ w.1 = 2 else v.1 = 0 ∧ w.1 ≠ 0)

theorem order_laws (k : ℕ) (top : Bool) : IsPartialOrder (Site k) (relation top) where
  refl _ := Or.inl ⟨rfl,le_rfl⟩
  trans := by
    rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,l⟩
    cases top <;> simp only [relation,Bool.false_eq_true,ite_true,ite_false]
    all_goals have bnd := j.isLt; have bnd' := l.isLt
    all_goals intro h h'; rcases h with ⟨eq,le⟩|⟨rfl,ac⟩ <;> rcases h' with ⟨eq',le'⟩|⟨rfl,bc⟩
    all_goals first | exact Or.inl ⟨eq.trans eq',le.trans le'⟩ | (right; constructor <;> first | rfl | omega | (apply Fin.ext; simp; omega) | simp_all)
  antisymm := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    cases top <;> simp only [relation,Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq]
    all_goals intro h h'; rcases h with ⟨eq,le⟩|⟨_,ac⟩ <;> rcases h' with ⟨eq',le'⟩|⟨_,bc⟩
    all_goals first | exact ⟨eq,le_antisymm le le'⟩ | (exfalso; simp_all)
    all_goals omega

theorem upper_series (k : ℕ) : SP (relation (k := k) true) Set.univ := by
  let X : Set (Site k) := {v | v.1 = 0}
  let Y : Set (Site k) := {v | v.1 = 1}
  let Z : Set (Site k) := {v | v.1 = 2 ∧ v.2 ≠ Fin.last k}
  let T : Set (Site k) := {v | v.1 = 2 ∧ v.2 = Fin.last k}
  have fiber (A : Set (Site k)) (j : Fin 3) (fixed : ∀ x ∈ A, x.1 = j) : SP (relation true) A := by
    refine SP.chain fun x hx y hy => ?_
    have e := (fixed x hx).trans (fixed y hy).symm
    rcases le_total x.2 y.2 with h|h
    · exact Or.inl (Or.inl ⟨e,h⟩)
    · exact Or.inr (Or.inl ⟨e.symm,h⟩)
  have sx := fiber X 0 (fun _ h => h)
  have sy := fiber Y 1 (fun _ h => h)
  have sz := fiber Z 2 (fun _ h => h.1)
  have st := fiber T 2 (fun _ h => h.1)
  have xy := SP.parallel sx sy (by rintro x (hx : x.1 = 0) (hy : x.1 = 1); omega)
    (by intro x hx y hy; change x.1 = 0 at hx; change y.1 = 1 at hy; simp [relation,hx,hy])
  have xyz := SP.parallel xy sz (by
    intro x hx hz
    change x.1 = 0 ∨ x.1 = 1 at hx
    have := hz.1; omega) (by
    intro x hx y hy
    change x.1 = 0 ∨ x.1 = 1 at hx
    rcases hy with ⟨hy,ht⟩
    rcases hx with hx|hx <;> simp [relation,hx,hy,ht])
  have all := SP.series xyz st (by
    intro x hx hz
    change (x.1 = 0 ∨ x.1 = 1) ∨ x.1 = 2 ∧ x.2 ≠ Fin.last k at hx
    have := hz.1; have := hz.2; omega) (by
    intro x hx y hy
    change (x.1 = 0 ∨ x.1 = 1) ∨ x.1 = 2 ∧ x.2 ≠ Fin.last k at hx
    rcases hy with ⟨hy,ht⟩
    rcases hx with (hx|hx)|⟨hx,_⟩
    · exact Or.inr ⟨ht,by simp [hx,hy]⟩
    · exact Or.inr ⟨ht,by simp [hx,hy]⟩
    · exact Or.inl ⟨hx.trans hy.symm,ht ▸ Fin.le_last _⟩)
  convert all using 1
  ext x
  change True ↔ ((x.1 = 0 ∨ x.1 = 1) ∨ x.1 = 2 ∧ x.2 ≠ Fin.last k) ∨ x.1 = 2 ∧ x.2 = Fin.last k
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 x.1 with h | h | h <;> by_cases e : x.2 = Fin.last k <;> tauto

theorem lower_not_series (k : ℕ) : ¬SP (relation (k := k+1) false) Set.univ := by
  intro sp
  let a : Site (k+1) := (1,0)
  let b : Site (k+1) := (1,Fin.last _)
  let c : Site (k+1) := (0,Fin.last _)
  let d : Site (k+1) := (2,Fin.last _)
  have neq : (0 : Fin (k+1+1)) ≠ Fin.last (k+1) := by intro h; have := congrArg Fin.val h; simp at this
  apply sp_nfree sp a trivial b trivial c trivial d trivial
  all_goals simp [a,b,c,d,relation,neq,Ne.symm neq]

end SeriesParallelWitness
