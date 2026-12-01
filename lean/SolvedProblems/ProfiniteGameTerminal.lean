module

public import SolvedProblems.ProfiniteGameChoices
public import SolvedProblems.ProfiniteGameBinders

@[expose] public section
noncomputable section
namespace ProfiniteGraph
open Set
namespace MFormula

def every {i s : ℕ} : (k : ℕ)→(Fin k→MFormula i s)→MFormula i s
  | 0,_=>truth
  | k+1,f=>(f 0).conj (every k (fun a=>f a.succ))

theorem eval_every {V : Type} {i s : ℕ} (R : V→V→Prop) (v : Fin i→V) (S : Fin s→Set V)
    (k : ℕ) (f : Fin k→MFormula i s) : (every k f).eval R v S ↔ ∀j,(f j).eval R v S := by
  induction k with
  | zero => exact ⟨fun _ j=>j.elim0,fun _=>eval_truth ..⟩
  | succ k ih => simp [every,eval,ih,Fin.forall_fin_succ]

theorem matrix_every {i s : ℕ} (k : ℕ) (f : Fin k→MFormula i s) (h : ∀j,Matrix (f j)) : Matrix (every k f) := by
  induction k with
  | zero => exact matrix_truth
  | succ k ih => exact .conj (h 0) (ih _ (fun l=>h l.succ))

theorem eval_relabel {V U : Type} (e : V ≃ U) (R : V→V→Prop) (Q : U→U→Prop)
    (matchEdges : ∀x y,Q (e x) (e y) ↔ R x y) {i s : ℕ} (φ : MFormula i s)
    (v : Fin i→V) (S : Fin s→Set V) (w : Fin i→U) (T : Fin s→Set U)
    (vert : ∀a,w a=e (v a)) (sets : ∀b u,e u∈T b ↔ u∈S b) :
    φ.eval Q w T ↔ φ.eval R v S := by
  induction φ with
  | equal a b => simp [eval,vert]
  | edge a b => simp [eval,vert,matchEdges]
  | mem a b => simpa only [eval,vert] using sets b (v a)
  | neg f ih => exact not_congr (ih _ _ _ _ vert sets)
  | conj f g ih jh => exact and_congr (ih _ _ _ _ vert sets) (jh _ _ _ _ vert sets)
  | allV f ih =>
    have each (x : V) : f.eval Q (Fin.cons (e x) w) T ↔ f.eval R (Fin.cons x v) S :=
      ih _ _ _ _ (fun a=>Fin.cases rfl (fun b=>vert b) a) sets
    exact ⟨fun h x=>(each x).mp (h _), fun h u=>by obtain ⟨x,rfl⟩:=e.surjective u;exact (each x).mpr (h _)⟩
  | allS f ih =>
    have each (A : Set V) (B : Set U) (eq : ∀x,e x∈B↔x∈A) :
        f.eval Q w (Fin.cons B T) ↔ f.eval R v (Fin.cons A S) :=
      ih _ _ _ _ vert (fun b=>Fin.cases eq (fun l=>sets l) b)
    constructor
    · intro h A;exact (each A (e '' A) (by simp)).mp (h _)
    · intro h B;exact (each (e ⁻¹' B) B (fun _=>Iff.rfl)).mpr (h _)
end MFormula

namespace Arena
open MFormula
variable {i s k : ℕ}
def agrees (j : Fin k) (u : Fin i) (b : Fin s) : MFormula i s :=
  .allV (imp ((MFormula.edge u.succ 0).conj (cellLabel j 0)) (readCell j 0 b))

def terminal (idx : Fin k→Fin s) : MFormula 0 s :=
  exV ((tag 2 0).conj (every k (fun j=>agrees j 0 (idx j))))
def sentence (k : ℕ) : MFormula 0 0 := bindGame k (fun _ b=>terminal b)

theorem terminal_prefix (k : ℕ) : Prefix k (sentence k) := by
  apply prefix_bindGame;intro m a b
  exact matrix_exV (.conj (matrix_tag ..) (matrix_every _ _ (fun j=>
    .allV (matrix_imp (.conj (.edge ..) (matrix_cell ..)) (matrix_read ..)))))

variable (C : Set (Cantor×Moves k)) (x : Cantor)
theorem agrees_eval (v : Fin i→Vertex k) (S : Fin s→Set (Vertex k)) (j : Fin k) (u : Fin i) (b : Fin s)
    {n} {a : Fin k→Fin n→ℕ} (hu : v u=Tv n a) : (agrees j u b).eval (edge C x) v S ↔
    ∀l : Fin n,a j l=decode j (S b) l := by
  simp only [agrees,MFormula.eval,eval_imp,eval_cell,Fin.cons_succ,Fin.cons_zero,hu]
  constructor
  · intro h l
    have e : edge C x (Tv n a) (Cv j l (a j l)) := ⟨l,rfl,rfl⟩
    exact (read_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mp (h _ ⟨e,⟨l.val,a j l,rfl⟩⟩)
  · rintro h w ⟨e,m,b',rfl⟩
    obtain ⟨l,rfl,rfl⟩:=e
    exact (read_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mpr (h l)

theorem eval_terminal (closed : IsClosed C) (idx : Fin k→Fin s) (S : Fin s→Set (Vertex k)) :
    (terminal idx).eval (edge C x) Fin.elim0 S ↔ (x,fun j=>decode j (S (idx j)))∉C := by
  classical
  rw [closed_prefix_test closed]
  simp only [terminal,eval_exV,MFormula.eval,eval_test,Fin.cons_zero,eval_every,not_forall]
  constructor
  · rintro ⟨u,⟨n,a,rfl,h⟩,all⟩
    have ea : a=(fun j (l : Fin n)=>decode j (S (idx j)) l.val) := by
      funext j l;exact (agrees_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mp (all j) l
    exact ⟨n,ea ▸ h⟩
  · rintro ⟨n,h⟩
    let a (j : Fin k) (l : Fin n) :=decode j (S (idx j)) l
    exact ⟨Tv n a,⟨n,a,rfl,h⟩,fun j=>(agrees_eval C x _ _ j _ _ (Fin.cons_zero ..)).mpr (fun _=>rfl)⟩

theorem game_truth (closed : IsClosed C) : (sentence k).eval (edge C x) Fin.elim0 Fin.elim0 ↔
    play k (fun v=>(x,v)∉C) := by
  let P (_ : Fin 0→Set (Vertex k)) (W : Fin k→Set (Vertex k)) := (x,fun j=>decode j (W j))∉C
  exact (eval_bindGame (edge C x) k (fun _ b=>terminal b) P (fun _ b S=>eval_terminal C x closed b S) Fin.elim0).trans
    (playWith_decode k decode decode_onto (fun v=>(x,v)∉C))

theorem tower_truth (closed : IsClosed C) : (Tower.graph (graph C x)).satisfies (sentence k).sentence ↔
    play k (fun v=>(x,v)∉C) := by
  rw [Tower.graph_truth]
  apply Iff.trans _ (game_truth C x closed)
  apply MFormula.eval_relabel (number k)
  · intro a b;simpa [graph] using linked_graph C x (number k a) (number k b)
  · exact fun a=>a.elim0
  · exact fun a=>a.elim0
end Arena
end ProfiniteGraph
