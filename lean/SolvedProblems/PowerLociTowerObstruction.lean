module
public import SolvedProblems.PowerLociCyclicTower
public import SolvedProblems.PowerLociRestrict
@[expose] public section
noncomputable section
namespace PowerLoci
open Function Classical
variable {B C : Type*} [PartialOrder B] [BoundedOrder B] [Nontrivial B] [PartialOrder C] [BoundedOrder C] [Nontrivial C]
variable {μ : B→ℝ} {ν : C→ℝ}

theorem tower_single_top (k : ℕ) (T : Aut μ) (i : Fin (k+1)) :
    tower k T (single i ⊤)=single ((finRotate _).symm i) ⊤ := by
  funext j
  rw [tower_step]
  by_cases eq : finRotate (k+1) j=i
  · have h := (finRotate (k+1)).eq_symm_apply.mpr eq
    rw [eq,single_at,show single ((finRotate (k+1)).symm i) (⊤:B) j=⊤ from by simp [single,h]]
    split
    · exact T.toOrderIso.map_top
    · rfl
  · have h : j≠(finRotate _).symm i := fun a => eq ((finRotate _).eq_symm_apply.mp a)
    rw [single_off eq,single_off h]
    split
    · exact T.toOrderIso.map_bot
    · rfl

theorem power_diagonal (k : ℕ) (T : Aut μ) (f : Fin (k+1)→B) :
    (tower k T : (Fin (k+1)→B)→_)^[k+1] f = diagonal (fun _ => T) f :=
  funext (tower_power k T f)

theorem tower_has_no_internal_root {T : Aut μ} (erg : Ergodic T) (k : ℕ) :
    ¬HasRoot (k+2) (tower (k+1) T) := by
  rintro ⟨r,root⟩
  let F := tower (k+1) T
  let base := diagonal (fun _ : Fin (k+2) => T)
  have comm : Intertwines r F F := root_commute root
  have baseComm : Intertwines r base base := by
    intro f
    exact (power_diagonal (k+1) T f) ▸ (power_diagonal (k+1) T (r f)) ▸ inter_iter comm (k+2) f
  have choice (i : Fin (k+2)) : ∃ j,r (single i ⊤)=single j ⊤ := all_atoms (fun _ => T) (fun _ => erg)
    (map_fixed_atom r baseComm (canonical_atom (fun _ => T) (fun _ => erg) i))
  choose σ eq using choice
  apply no_root_of_rotation k σ
  intro i
  apply single_index_injective (B:=B)
  calc single (σ^[k+2] i) ⊤ = (r : (Fin (k+2)→B)→_)^[k+2] (single i ⊤) := inter_iter (f:=fun i : Fin (k+2) => single i (⊤:B)) (s:=σ) (t:=(r : (Fin (k+2)→B)→_)) (fun i => (eq i).symm) _ i
       _ = F (single i ⊤) := root _
       _ = _ := tower_single_top _ _ _

theorem tower_conjugate_iff (μ0 : μ ⊥=0) (ν0 : ν ⊥=0) {T : Aut μ} {U : Aut ν} (et : Ergodic T) (eu : Ergodic U)
    (k : ℕ) : Conjugate (tower k T) (tower k U) ↔ Conjugate T U := by
  constructor
  · rintro ⟨e,inter⟩
    let F := fun _ : Fin (k+1) => T
    let G := fun _ : Fin (k+1) => U
    have inter' : Intertwines e (diagonal F) (diagonal G) := by
      intro f
      rw [←power_diagonal k T f,←power_diagonal k U (e f)]; exact inter_iter inter _ f
    obtain ⟨j,move⟩ := all_atoms G (fun _ => eu) (map_fixed_atom e inter' (canonical_atom F (fun _ => et) 0))
    exact ⟨restricted μ0 ν0 move,restricted_intertwines inter' μ0 ν0 move⟩
  · rintro ⟨e,inter⟩; exact ⟨_,tower_congr inter k⟩

end PowerLoci
