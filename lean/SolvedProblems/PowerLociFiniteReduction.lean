module
public import SolvedProblems.PowerLociTowerObstruction
@[expose] public section
noncomputable section
namespace PowerLoci
open Function Classical Finset
variable {B : Type*} [PartialOrder B] [BoundedOrder B] [Nontrivial B] {μ : B→ℝ}

def types (n : ℕ) (T U : Aut μ) (i : Fin (n+1)) := if i=0 then T else U
def unionAction (n : ℕ) (T U : Aut μ) := diagonal (types n T U)

theorem copies_ergodic (n : ℕ) {T U : Aut μ} (et : Ergodic T) (eu : Ergodic U) (i : Fin (n+1)) :
    Ergodic (types n T U i) := by by_cases eq : i=0 <;> simp [types,eq,et,eu]

theorem union_root_iff (μ0 : μ ⊥=0) {T U : Aut μ} (et : Ergodic T) (eu : Ergodic U)
    (k : ℕ) (noroot : ¬HasRoot (k+1) T) : HasRoot (k+1) (unionAction k T U) ↔ Conjugate T U := by
  let F := types k T U
  have erg : ∀ i,Ergodic (F i) := copies_ergodic k et eu
  constructor
  · rintro ⟨r,root⟩
    have comm : Intertwines r (diagonal F) (diagonal F) := root_commute root
    obtain ⟨j,move⟩ := all_atoms F erg (map_fixed_atom r comm (canonical_atom F erg 0))
    by_cases eq : j=0
    · subst j
      have rr := restricted_power μ0 move (k+1) F root
      exact (noroot (by simpa [F,types] using rr)).elim
    · have ii := restricted_intertwines comm μ0 μ0 move
      exact ⟨restricted μ0 μ0 move,by simpa [F,types,eq] using ii⟩
  · rintro ⟨e,inter⟩
    let J : Fin (k+1)→Aut μ := fun i => if i=0 then reflIso μ else e
    let A := remap (Equiv.refl _) J
    have fixed (i : Fin (k+1)) : Intertwines (J i) T (F i) := by
      by_cases eq : i=0 <;> simp only [J,F,types,eq,ite_true,ite_false]
      · exact fun _ => rfl
      · exact inter
    have along : Intertwines A (diagonal fun _ => T) (diagonal F) := by
      intro f; funext i; exact fixed i (f i)
    let H := (A.reverse.thenIso (tower k T)).thenIso A
    have transport (f : Fin (k+1)→B) : A (tower k T f)=H (A f) := by
      change A (tower k T f)=A (tower k T (A.reverse (A f))); rw [A.reverse_apply]
    refine ⟨H,fun f => ?_⟩
    obtain ⟨g,rfl⟩ := A.toOrderIso.surjective f
    calc (H : (Fin (k+1)→B)→_)^[k+1] (A g) = A ((tower k T : (Fin (k+1)→B)→_)^[k+1] g) :=
           (inter_iter (f:=(A : (Fin (k+1)→B)→_)) transport _ _).symm
         _ = unionAction k T U (A g) := by rw [power_diagonal]; exact along g

theorem mean_constant {ι : Type*} [Fintype ι] [Nonempty ι] (μ : B→ℝ) (x : B) :
    meanMass μ (fun _ : ι => x)=μ x := by
  simp [meanMass,nsmul_eq_mul,←mul_assoc,Fintype.card_ne_zero]

def reduction (k : ℕ) (T U : Aut μ) := unionAction (k+1) (tower (k+1) T) (tower (k+1) U)

/-- Diagram of fixed finite levels for every exponent n≥2. It keeps one tower
over T and n−1 over U. Roots and conjugacies range over all mass-preserving
order automorphisms of the indicated event algebras. -/
theorem power_reduction_iff (μ0 : μ ⊥=0) (k : ℕ) (T U : Aut μ) (et : Ergodic T) (eu : Ergodic U) :
    HasRoot (k+2) (reduction k T U) ↔ Conjugate T U := by
  have zero : meanMass μ (⊥ : Fin (k+2)→B)=0 := (mean_constant (ι:=Fin (k+2)) μ ⊥).trans μ0
  exact (union_root_iff zero (tower_ergodic et _) (tower_ergodic eu _) (k+1) (tower_has_no_internal_root et k)).trans
    (tower_conjugate_iff μ0 μ0 et eu (k+1))

theorem reduction_components (μ0 : μ ⊥=0) (μ1 : μ ⊤=1) (k : ℕ) (T U : Aut μ) (et : Ergodic T) (eu : Ergodic U) :
    (Nonempty (Fin (k+2) ≃ {a // FixedAtom (reduction k T U) a})) ∧
      ∀ a,FixedAtom (reduction k T U) a → meanMass (meanMass μ) a = (k+2:ℝ)⁻¹ := by
  let F := types (k+1) (tower (k+1) T) (tower (k+1) U)
  have erg : ∀ i,Ergodic (F i) := copies_ergodic (k+1) (tower_ergodic et (k+1)) (tower_ergodic eu (k+1))
  let f (i : Fin (k+2)) : {a // FixedAtom (reduction k T U) a} := ⟨single i ⊤,canonical_atom F erg i⟩
  have onto : Surjective f := by
    rintro ⟨a,h⟩
    obtain ⟨i,eq⟩ := all_atoms F erg h
    exact ⟨i,Subtype.ext eq.symm⟩
  refine ⟨⟨Equiv.ofBijective f ⟨fun _ _ h => single_index_injective (congrArg Subtype.val h),onto⟩⟩,?_⟩
  intro a h
  obtain ⟨i,rfl⟩ := all_atoms F erg h
  have zero : meanMass μ (⊥ : Fin (k+2)→B)=0 := (mean_constant (ι:=Fin (k+2)) μ ⊥).trans μ0
  rw [single_mass zero]
  have one : meanMass μ (⊤ : Fin (k+2)→B)=1 := (mean_constant (ι:=Fin (k+2)) μ ⊤).trans μ1
  simp [one,add_assoc]

end PowerLoci
