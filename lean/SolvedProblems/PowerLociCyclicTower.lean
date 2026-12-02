module
public import SolvedProblems.PowerLociEventActions
public import Mathlib.GroupTheory.OrderOfElement
@[expose] public section
noncomputable section
namespace PowerLoci
open Function
variable {B : Type*} [PartialOrder B] {μ : B→ℝ}

def tower (k : ℕ) (T : Aut μ) : Aut (meanMass (ι:=Fin (k+1)) μ) :=
  remap (finRotate (k+1)) (fun i => if i=Fin.last k then T else reflIso μ)

theorem tower_step (k : ℕ) (T : Aut μ) (f : Fin (k+1)→B) (i : Fin (k+1)) :
    tower k T f i = if i=Fin.last k then T (f (finRotate _ i)) else f (finRotate _ i) := by
  rw [tower,remap_apply]
  split <;> rfl

theorem iterate_at_zero (k : ℕ) (T : Aut μ) (j : ℕ) (lt : j<k+1) (f : Fin (k+1)→B) :
    (tower k T : (Fin (k+1)→B)→_)^[j] f 0 = f ⟨j,lt⟩ := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    have jk : j<k := by omega
    have ne : (⟨j,by omega⟩ : Fin (k+1)) ≠ Fin.last k := by intro eq; have := congrArg Fin.val eq; simpa [jk.ne] using this
    rw [iterate_succ_apply,ih (by omega),tower_step,if_neg ne,finRotate_of_lt jk]

theorem tower_power (k : ℕ) (T : Aut μ) (f : Fin (k+1)→B) (i : Fin (k+1)) :
    (tower k T : (Fin (k+1)→B)→_)^[k+1] f i = T (f i) := by
  let F := (tower k T : (Fin (k+1)→B)→_)
  have zero (g : Fin (k+1)→B) : F^[k+1] g 0=T (g 0) := by
    change (tower k T : (Fin (k+1)→B)→_)^[k+1] g 0=_
    rw [iterate_succ_apply,iterate_at_zero k T k (by omega)]
    change tower k T g (Fin.last k)=_
    rw [tower_step,if_pos (rfl : Fin.last k=Fin.last k),finRotate_last]
  calc F^[k+1] f i = F^[i.val] (F^[k+1] f) 0 := (iterate_at_zero k T i.val i.isLt _).symm
       _ = F^[k+1] (F^[i.val] f) 0 := congrFun ((Commute.iterate_iterate_self F i.val (k+1)) f) 0
       _ = T (f i) := by rw [zero,iterate_at_zero k T i.val i.isLt]

theorem tower_ergodic [BoundedOrder B] {T : Aut μ} (h : Ergodic T) (k : ℕ) : Ergodic (tower k T) := by
  intro f fixed
  have same (i : Fin (k+1)) : f i=f 0 := (iterate_at_zero k T i.val i.isLt _).symm.trans
    (congrFun (iterate_fixed fixed _) 0)
  have root : T (f 0)=f 0 := (tower_power k T f 0).symm.trans (congrFun (iterate_fixed fixed _) 0)
  rcases h _ root with hb | ht
  · exact Or.inl (funext fun i => (same i).trans hb)
  · exact Or.inr (funext fun i => (same i).trans ht)

theorem tower_congr {C : Type*} [PartialOrder C] {ν : C→ℝ} {T : Aut μ} {U : Aut ν}
    {e : Iso μ ν} (inter : Intertwines e T U) (k : ℕ) :
    Intertwines (remap (Equiv.refl (Fin (k+1))) (fun _ => e)) (tower k T) (tower k U) := by
  intro f
  funext i
  change e (tower k T f i)=tower k U (fun j => e (f j)) i
  rw [tower_step,tower_step]
  split
  · exact inter _
  · rfl

theorem no_root_of_rotation (k : ℕ) (σ : Fin (k+2)→Fin (k+2)) :
    ¬∀ i,σ^[k+2] i=(finRotate (k+2)).symm i := by
  intro power
  let ρ := finRotate (k+2)
  have comm (i : Fin (k+2)) : σ (ρ i)=ρ (σ i) := by
    apply ρ.symm.injective
    have h := root_commute power (ρ i)
    simpa [ρ] using h.symm
  have transl (i : Fin (k+2)) : σ i = σ 0+i := by
    have h := inter_iter comm i.val 0
    rw [← finCycle_eq_finRotate_iterate (k:=i)] at h
    simpa [finCycle_apply,add_comm] using h
  have natstep (n : ℕ) : σ^[n] 0=n • σ 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',transl,ih,succ_nsmul]; exact add_comm _ _
  have bot : σ^[k+2] 0=0 := by
    rw [natstep]; simpa only [Fintype.card_fin] using (card_nsmul_eq_zero : Fintype.card (Fin (k+2)) • σ 0 = 0)
  have last : (ρ.symm 0 : Fin (k+2))=Fin.last (k+1) := ρ.symm_apply_eq.mpr finRotate_last.symm
  have eq := bot.symm.trans ((power 0).trans last)
  have num := congrArg Fin.val eq
  simp at num

end PowerLoci
