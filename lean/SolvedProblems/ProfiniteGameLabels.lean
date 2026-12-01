module

public import SolvedProblems.ProfiniteGameArena

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Arena
open MFormula Set
variable {k i s : ℕ}
abbrev Rv (j : Fin k) (n : ℕ) : Vertex k := .inl (row j n)
abbrev Cv (j : Fin k) (n a : ℕ) : Vertex k := .inl (cell j n a)
abbrev Tv (n : ℕ) (a : Fin k→Fin n→ℕ) : Vertex k := .inl (test n a)

def rowLabel (j : Fin k) (u : Fin i) : MFormula i s := tag (4+3*j.val) u
def zeroLabel (j : Fin k) (u : Fin i) : MFormula i s := tag (5+3*j.val) u
def cellLabel (j : Fin k) (u : Fin i) : MFormula i s :=
  ((zeroLabel j u).neg.conj (tag (6+3*j.val) u).neg).neg

variable (C : Set (Cantor×Moves k)) (x : Cantor)
private theorem row_size (j : Fin k) (w : Vertex k) : 4+3*j.val=Tagged.size (tagSize C x) w ↔ ∃n,w=Rv j n := by
  classical
  rcases w with (⟨l,n⟩|⟨l,n,v⟩|⟨n,a⟩)|p
  · simp [Tagged.size,tagSize,Rv,row,Fin.ext_iff];omega
  · simp [Tagged.size,tagSize,Rv,Cv,row,cell];split <;> omega
  · simp [Tagged.size,tagSize,Rv,row];split <;> omega
  · simp [Tagged.size,Rv] <;> omega
private theorem zero_size (j : Fin k) (w : Vertex k) : 5+3*j.val=Tagged.size (tagSize C x) w ↔ ∃n,w=Cv j n 0 := by
  classical
  rcases w with (⟨l,n⟩|⟨l,n,v⟩|⟨n,a⟩)|p
  · simp [Tagged.size,tagSize,Cv,cell];omega
  · simp [Tagged.size,tagSize,Cv,cell,Fin.ext_iff];split <;> rename_i h <;> simp [h] <;> omega
  · simp [Tagged.size,tagSize,Cv,cell];split <;> omega
  · simp [Tagged.size,Cv] <;> omega
private theorem full_size (j : Fin k) (w : Vertex k) :
    (5+3*j.val=Tagged.size (tagSize C x) w ∨ 6+3*j.val=Tagged.size (tagSize C x) w) ↔ ∃n v,w=Cv j n v := by
  classical
  rcases w with (⟨l,n⟩|⟨l,n,v⟩|⟨n,a⟩)|p
  · simp [Tagged.size,tagSize,Cv,cell];omega
  · simp [Tagged.size,tagSize,Cv,cell,Fin.ext_iff];split <;> omega
  · simp [Tagged.size,tagSize,Cv,cell];split <;> omega
  · simp [Tagged.size,Cv] <;> omega
private theorem test_size (w : Vertex k) :
    2=Tagged.size (tagSize C x) w ↔ ∃n a,w=Tv n a ∧ ¬permits C n (fun l=>x l) a := by
  classical
  rcases w with (⟨l,n⟩|⟨l,n,v⟩|⟨n,a⟩)|p
  · simp [Tagged.size,tagSize,Tv,test];omega
  · simp [Tagged.size,tagSize,Tv,test];split <;> omega
  · constructor
    · intro h
      refine ⟨n,a,rfl,?_⟩
      intro perm
      simp [Tagged.size,tagSize,perm] at h
    · rintro ⟨m,b,h,nb⟩
      have e : (Sigma.mk (β:=fun n=>Fin k→Fin n→ℕ) n a)=⟨m,b⟩ := Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))
      cases e
      simp [Tagged.size,tagSize,nb]
  · simp [Tagged.size,Tv]

variable (v : Fin i→Vertex k) (W : Fin s→Set (Vertex k)) (j : Fin k) (a : Fin i)
theorem eval_row : (rowLabel j a).eval (edge C x) v W ↔ ∃n,v a=Rv j n :=
  (Tagged.tag_recognition _ _ (two C x) _ ..).trans (row_size C x j _)
theorem eval_zero : (zeroLabel j a).eval (edge C x) v W ↔ ∃n,v a=Cv j n 0 :=
  (Tagged.tag_recognition _ _ (two C x) _ ..).trans (zero_size C x j _)
theorem eval_cell : (cellLabel j a).eval (edge C x) v W ↔ ∃n b,v a=Cv j n b := by
  classical
  change (¬(¬_ ∧ ¬_)) ↔ _
  rw [←full_size C x j (v a)]
  simp only [zeroLabel,Tagged.tag_recognition _ _ (two C x),not_and_or,not_not]
theorem eval_test : (tag 2 a).eval (edge C x) v W ↔ ∃n z,v a=Tv n z ∧ ¬permits C n (fun l=>x l) z :=
  (Tagged.tag_recognition _ _ (two C x) _ ..).trans (test_size C x _)

@[simp] theorem row_cell_edge (j l : Fin k) (n m b : ℕ) : edge C x (Rv j n) (Cv l m b) ↔ j=l ∧ n=m := Iff.rfl
@[simp] theorem test_cell_edge (n) (a : Fin k→Fin n→ℕ) (j : Fin k) (m b : ℕ) :
    edge C x (Tv n a) (Cv j m b) ↔ ∃i : Fin n,i.val=m ∧ a j i=b := Iff.rfl
end ProfiniteGraph.Arena
