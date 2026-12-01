module

public import SolvedProblems.ProfiniteClosedGames

@[expose] public section
noncomputable section
namespace ProfiniteGraph
open Set

def playWith (W : Type) : (k : ℕ)→((Fin k→W)→Prop)→Prop
  | 0,F=>F Fin.elim0
  | k+1,F=>∃y : W,¬playWith W k (fun v=>F (Fin.cons y v))

theorem playWith_decode {W : Type} (k : ℕ) (d : Fin k→W→Baire) (onto : ∀i,Function.Surjective (d i))
    (F : Moves k→Prop) : playWith W k (fun w=>F (fun i=>d i (w i))) ↔ play k F := by
  induction k with
  | zero =>
    change F _ ↔ F _
    have eq : (fun i : Fin 0=>d i (Fin.elim0 i))=Fin.elim0 := funext (fun i=>i.elim0)
    rw [eq]
  | succ k ih =>
    change (∃w,¬playWith W k _) ↔ ∃b,¬play k _
    have single (w : W) : playWith W k (fun v=>F (fun i=>d i ((Fin.cons w v : Fin (k+1)→W) i))) ↔
        play k (fun v=>F (Fin.cons (d 0 w) v)) := by
      have eq (v : Fin k→W) : (fun i=>d i ((Fin.cons w v : Fin (k+1)→W) i))=Fin.cons (d 0 w) (fun i=>d i.succ (v i)) := by
        funext i;exact Fin.cases rfl (fun _=>rfl) i
      simp only [eq];exact ih _ (fun i=>onto i.succ) (fun v=>F (Fin.cons (d 0 w) v))
    constructor
    · rintro ⟨w,h⟩;exact ⟨d 0 w,mt (single w).mpr h⟩
    · rintro ⟨b,h⟩;obtain ⟨w,rfl⟩:=onto 0 b;exact ⟨w,mt (single w).mp h⟩

namespace MFormula
abbrev Terminal (s k : ℕ) := ∀{m : ℕ},(Fin s→Fin m)→(Fin k→Fin m)→MFormula 0 m

def bindGame : (k : ℕ)→{s : ℕ}→Terminal s k→MFormula 0 s
  | 0,_,mat=>mat id Fin.elim0
  | k+1,s,mat=>(bindGame k (s:=s+1) (fun old rest=>mat (old ∘ Fin.succ) (Fin.cons (old 0) rest))).allS.neg

theorem prefix_bindGame (k : ℕ) {s : ℕ} (mat : Terminal s k)
    (ok : ∀{m : ℕ} (a : Fin s→Fin m) (b : Fin k→Fin m),Matrix (mat a b)) : Prefix k (bindGame k mat) := by
  induction k generalizing s with
  | zero => exact .zero (ok ..)
  | succ k ih => exact .step (ih _ (fun a b=>ok ..))

theorem eval_bindGame {V : Type} (R : V→V→Prop) (k : ℕ) {s : ℕ} (mat : Terminal s k)
    (P : (Fin s→Set V)→(Fin k→Set V)→Prop)
    (sem : ∀{m : ℕ} (a : Fin s→Fin m) (b : Fin k→Fin m) (Z : Fin m→Set V),
       (mat a b).eval R Fin.elim0 Z ↔ P (Z ∘ a) (Z ∘ b)) (S : Fin s→Set V) :
    (bindGame k mat).eval R Fin.elim0 S ↔ playWith (Set V) k (P S) := by
  induction k generalizing s with
  | zero =>
    have eq : S ∘ (Fin.elim0 : Fin 0→Fin s)=Fin.elim0 := funext (fun i=>i.elim0)
    simpa only [bindGame,playWith,Function.comp_id,eq] using sem id Fin.elim0 S
  | succ k ih =>
    classical
    let N : Terminal (s+1) k:=fun a b=>mat (a ∘ Fin.succ) (Fin.cons (a 0) b)
    change (¬∀W,(bindGame k N).eval R Fin.elim0 (Fin.cons W S)) ↔ ∃W,¬playWith (Set V) k _
    rw [not_forall];apply exists_congr;intro W;apply not_congr
    let Q (old : Fin (s+1)→Set V) (new : Fin k→Set V):=P (old ∘ Fin.succ) (Fin.cons (old 0) new)
    have sem' {m} (a : Fin (s+1)→Fin m) (b : Fin k→Fin m) (Z : Fin m→Set V) :
        (N a b).eval R Fin.elim0 Z ↔ Q (Z ∘ a) (Z ∘ b) := by
      have eq : Z ∘ Fin.cons (a 0) b=Fin.cons (Z (a 0)) (Z ∘ b) := by
        funext i;exact Fin.cases rfl (fun _=>rfl) i
      simpa only [N,Q,Function.comp_apply,eq,Function.comp_assoc] using sem (a ∘ Fin.succ) (Fin.cons (a 0) b) Z
    exact ih N Q (@sem') (Fin.cons W S)
end MFormula
end ProfiniteGraph
