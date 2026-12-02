module

public import SolvedProblems.UncountableHypergraphDiagonal
public import SolvedProblems.HypergraphCantorWords
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
noncomputable section
namespace HypergraphFusion
open Set Filter HypergraphDiagonal Classical
theorem separate_eventually {k : ℕ} (z : Fin k → D) (inj : Function.Injective z) :
    ∀ᶠ n : ℕ in atTop,∀ i j : Fin k,i≠j → ∃ l<n,z i l≠z j l := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr; intro j
  by_cases eq : i=j
  · exact Eventually.of_forall fun _ h => (h eq).elim
  · obtain ⟨l,hl⟩ : ∃ l,z i l≠z j l := by simpa [funext_iff] using (show z i ≠ z j from fun e => eq (inj e))
    exact (eventually_gt_atTop l).mono fun n nh _ => ⟨l,nh,hl⟩

theorem separated_cells {T : Tree} (h : GoodTree T) {k n : ℕ} {z : Fin k→D}
    (apart : ∀ i j : Fin k,i≠j → ∃ l<n,z i l≠z j l)
    {s : Fin k→Level n} (mem : ∀ i,z i∈cyl (T n (s i))) : Function.Injective s := by
  intro i j eq
  by_contra ne
  obtain ⟨l,ln,neq⟩ := apart i j ne
  have ai := mem i l (ln.trans_le (level_length h n _))
  have aj := mem j l (ln.trans_le (level_length h n _))
  rw [eq] at ai
  exact neq (ai.trans aj.symm)

abbrev Pattern := Σ n : ℕ,Σ k : ℕ,(Fin n→Bool) × (Fin n→Fin k)
def order (p : Pattern) : ℕ := p.2.1
def tag (p : Pattern) := p.2.2.1
def coordinateIndex (p : Pattern) := p.2.2.2
def mixedTags (p : Pattern) := ∃ i j,tag p i ≠ tag p j
def tuple (p : Pattern) (c : Index) (z : Fin (order p)→D) : Fin p.1→Vertex :=
  fun i => (c,tag p i,z (coordinateIndex p i))

theorem mixed_iff (H : Family) (c : Index) (P : Set D) :
    Mixed H c P ↔ ∃ p : Pattern,mixedTags p ∧ ∃ z : Fin (order p)→D,
      Function.Injective z ∧ (∀ i,z i∈P) ∧ tuple p c z ∈ H p.1 := by
  constructor
  · rintro ⟨n,t,ht,all,i,j,diff⟩
    let a (i : Fin n) := (t i).2.2
    let Y := range a
    letI : Fintype Y := Fintype.ofFinite _
    let iso := Fintype.equivFin Y
    let v (i : Fin n) := iso ⟨a i,mem_range_self i⟩
    let p : Pattern := ⟨n,Fintype.card Y,fun i => (t i).2.1,v⟩
    let z (i : Fin (Fintype.card Y)) : D := (iso.symm i).val
    have eq (i : Fin n) : z (v i)=a i := congrArg Subtype.val (iso.symm_apply_apply _)
    refine ⟨p,⟨i,j,diff⟩,z,Subtype.val_injective.comp iso.symm.injective,?_,?_⟩
    · intro q
      obtain ⟨i,h⟩ := (iso.symm q).prop
      change (iso.symm q).val ∈ P
      rw [←h]; exact (all i).2
    · convert ht using 1
      funext i
      exact Prod.ext (all i).1.symm (Prod.ext rfl (eq i))
  · rintro ⟨p,⟨i,j,neq⟩,z,_,zin,he⟩
    exact ⟨_,_,he,fun i => ⟨rfl,zin _⟩,i,j,neq⟩

end HypergraphFusion
