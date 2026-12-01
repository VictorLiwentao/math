module

public import SolvedProblems.ProfiniteGameLabels

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Arena
open MFormula Set
variable {k i s : ℕ}

def candidate (j : Fin k) (r u : Fin i) (b : Fin s) : MFormula i s :=
  (MFormula.edge r u).conj ((cellLabel j u).conj (.mem u b))

def uniqueCell (j : Fin k) (r : Fin i) (b : Fin s) : MFormula i s :=
  exV ((candidate j r.succ 0 b).conj (.allV (imp (candidate j r.succ.succ 0 b) (.equal 0 (Fin.succ 0)))))

def good (j : Fin k) (b : Fin s) : MFormula i s :=
  .allV (imp (rowLabel j 0) (uniqueCell j 0 b))

def readCell (j : Fin k) (u : Fin i) (b : Fin s) : MFormula i s :=
  (imp (good j b) (.mem u b)).conj (imp (good j b).neg (zeroLabel j u))

def Good (j : Fin k) (W : Set (Vertex k)) := ∀n,∃!a,Cv j n a∈W
def decode (j : Fin k) (W : Set (Vertex k)) (n : ℕ) : ℕ := by
  classical exact if h : Good j W then Classical.choose (h n).exists else 0

theorem decode_onto (j : Fin k) : Function.Surjective (decode j) := by
  classical
  intro f
  let W : Set (Vertex k):={u|∃n,u=Cv j n (f n)}
  have picked (n a : ℕ) : Cv j n a∈W ↔ a=f n := by simp [W,Cv,cell]
  have h : Good j W := fun n=>⟨f n,(picked ..).2 rfl,fun _ hv=>(picked ..).1 hv⟩
  refine ⟨W,funext (fun n=>?_)⟩
  simp only [decode,dif_pos h]
  exact (picked ..).mp (Classical.choose_spec (h n).exists)

theorem candidate_eval (C : Set (Cantor×Moves k)) (x : Cantor) (v : Fin i→Vertex k)
    (S : Fin s→Set (Vertex k)) (j : Fin k) (r u : Fin i) (b : Fin s) {n} (hr : v r=Rv j n) :
    (candidate j r u b).eval (edge C x) v S ↔ ∃a,v u=Cv j n a ∧ Cv j n a∈S b := by
  change (edge C x (v r) (v u) ∧ (cellLabel j u).eval _ v S ∧ v u∈S b) ↔ _
  rw [hr,eval_cell];constructor
  · rintro ⟨e,⟨m,a,hm⟩,hs⟩;rw [hm,row_cell_edge] at e;rw [hm] at hs;exact e.2 ▸ ⟨a,hm,hs⟩
  · rintro ⟨a,h,hs⟩;rw [h];exact ⟨⟨rfl,rfl⟩,⟨n,a,rfl⟩,hs⟩

theorem unique_eval (C : Set (Cantor×Moves k)) (x : Cantor) (v : Fin i→Vertex k)
    (S : Fin s→Set (Vertex k)) (j : Fin k) (r : Fin i) (b : Fin s) {n} (hr : v r=Rv j n) :
    (uniqueCell j r b).eval (edge C x) v S ↔ ∃!a,Cv j n a∈S b := by
  have one (w : Vertex k) : (candidate j r.succ 0 b).eval (edge C x) (Fin.cons w v) S ↔
      ∃a,w=Cv j n a ∧ Cv j n a∈S b := candidate_eval C x _ S j r.succ 0 b hr
  have two' (w y : Vertex k) : (candidate j r.succ.succ 0 b).eval (edge C x) (Fin.cons y (Fin.cons w v)) S ↔
      ∃a,y=Cv j n a ∧ Cv j n a∈S b := candidate_eval C x _ S j r.succ.succ 0 b hr
  simp only [uniqueCell,eval_exV,MFormula.eval,eval_imp,one,two',Fin.cons_zero,Fin.cons_succ]
  constructor
  · rintro ⟨u,⟨a,hu,ha⟩,uniq⟩
    refine ⟨a,ha,fun l hl=>?_⟩
    have eq: Cv j n l=Cv j n a := (uniq _ ⟨l,rfl,hl⟩).trans hu
    simpa [Cv,cell] using eq
  · rintro ⟨a,ha,uniq⟩
    refine ⟨Cv j n a,⟨a,rfl,ha⟩,?_⟩
    rintro u ⟨v,rfl,hv⟩;rw [uniq v hv]

theorem good_eval (C : Set (Cantor×Moves k)) (x : Cantor) (v : Fin i→Vertex k)
    (S : Fin s→Set (Vertex k)) (j : Fin k) (b : Fin s) :
    (good j b).eval (edge C x) v S ↔ Good j (S b) := by
  simp only [good,MFormula.eval,eval_imp,eval_row,Fin.cons_zero]
  constructor
  · intro h n
    exact (unique_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mp (h (Rv j n) ⟨n,rfl⟩)
  · rintro h u ⟨n,rfl⟩
    exact (unique_eval C x _ _ _ _ _ (Fin.cons_zero ..)).mpr (h n)

theorem read_eval (C : Set (Cantor×Moves k)) (x : Cantor) (v : Fin i→Vertex k)
    (S : Fin s→Set (Vertex k)) (j : Fin k) (u : Fin i) (b : Fin s) {n a}
    (hu : v u=Cv j n a) : (readCell j u b).eval (edge C x) v S ↔ a=decode j (S b) n := by
  classical
  simp only [readCell,MFormula.eval,eval_imp,eval_zero,good_eval,hu]
  by_cases h : Good j (S b)
  · simp only [h,not_true_eq_false,false_implies,true_implies,and_true,decode,dif_pos]
    constructor
    · intro ha;exact (h n).unique ha (Classical.choose_spec (h n).exists)
    · rintro rfl;exact Classical.choose_spec (h n).exists
  · simp [h,decode,Cv,cell]

theorem matrix_cell (j : Fin k) (u : Fin i) : Matrix (cellLabel (s:=s) j u) := .neg (.conj (.neg (matrix_tag ..)) (.neg (matrix_tag ..)))
theorem matrix_candidate (j : Fin k) (r u : Fin i) (b : Fin s) : Matrix (candidate j r u b) :=
  .conj (.edge ..) (.conj (matrix_cell ..) (.mem ..))
theorem matrix_good (j : Fin k) (b : Fin s) : Matrix (good (i:=i) j b) :=
  .allV (matrix_imp (matrix_tag ..) (matrix_exV (.conj (matrix_candidate ..)
    (.allV (matrix_imp (matrix_candidate ..) (.equal ..))))))
theorem matrix_read (j : Fin k) (u : Fin i) (b : Fin s) : Matrix (readCell j u b) :=
  .conj (matrix_imp (matrix_good ..) (.mem ..)) (matrix_imp (.neg (matrix_good ..)) (matrix_tag ..))
end ProfiniteGraph.Arena
