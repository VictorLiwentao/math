module

public import SolvedProblems.ProfiniteArithmeticTemplates

@[expose] public section
noncomputable section
open Classical
namespace ProfiniteGraph.Coding
open Function Arithmetic Element Set Nat.Partrec
abbrev args (c : C) := ((val c).unpair.1,(val c).unpair.2.unpair.1,(val c).unpair.2.unpair.2)
def lowerBinder (tag : C) (p : C) :=
  let n:=val tag/2
  if val tag%2=0 then Pure.all (numName n) (imp (guardCode (numName n)) p) else Pure.all (setName n) p

/-- Compile arbitrary arithmetic syntax trees uniformly, using the even group
variables for numbers and the odd group variables for sets. -/
def lower : C→C
  | .succ=>top
  | .rfind' p=>neg (lower p)
  | .pair p q=>conj (lower p) (lower q)
  | .comp k p=>atomCode (val k) (args p).1 (args p).2.1 (args p).2.2
  | .prec t p=>lowerBinder t (lower p)
  | _=>bottom

/-- A strict upper bound on the arithmetic variable names read by any atom. -/
def support : C→ℕ
  | .rfind' p | .prec _ p=>support p
  | .pair p q=>max (support p) (support q)
  | .comp _ p=>(args p).1+(args p).2.1+(args p).2.2+1
  | _=>0

def Matches (u : ℕ→Element graph) (v : ℕ→ℕ) (S : ℕ→Set ℕ) (k : ℕ) :=
  (∀j<k,Good (u (numName j)) (v j)) ∧ (∀j<k,∀a,Reads (u (setName j)) a ↔ a∈S j)

theorem matches_mono {u v S k l} (h : Matches u v S k) (le : l≤k) : Matches u v S l :=
  ⟨fun j jh=>h.1 j (lt_of_lt_of_le jh le),fun j jh=>h.2 j (lt_of_lt_of_le jh le)⟩

theorem update_num {u v S k} (h : Matches u v S k) {g n a} (good : Good g a) :
    Matches (update u (numName n) g) (update v n a) S k := by
  constructor
  · intro j hj;by_cases e:j=n
    · subst j;simpa using good
    · simpa [e,show numName j≠numName n by unfold numName;omega] using h.1 j hj
  · intro j hj t;simpa [show setName j≠numName n by unfold setName numName;omega] using h.2 j hj t

theorem update_set {u v S k} (h : Matches u v S k) {g n A} (read : ∀a,Reads g a ↔ a∈A) :
    Matches (update u (setName n) g) v (update S n A) k := by
  constructor
  · intro j hj;simpa [show numName j≠setName n by unfold setName numName;omega] using h.1 j hj
  · intro j hj t;by_cases e:j=n
    · subst j;simpa using read t
    · simpa [e,show setName j≠setName n by unfold setName;omega] using h.2 j hj t

def representsSet (A : Set ℕ) : Element graph :=
  Element.sign (fun z=>decide (∃n,Arithmetic.index (numberNode n)=z ∧ n∈A))

theorem representsSet_correct (A : Set ℕ) (n : ℕ) : Reads (representsSet A) n ↔ n∈A := by
  change decide (∃a,Arithmetic.index (numberNode a)=Arithmetic.index (numberNode n) ∧ a∈A)=true ↔ _
  simp [numberNode]

theorem lower_correct (p : C) (u v S) (h : Matches u v S (support p)) :
    Pure.eval u (lower p) ↔ Second.eval v S p := by
  induction p generalizing u v S with
  | zero | succ | left | right=>rfl
  | rfind' p ih=>exact not_congr (ih u v S h)
  | pair p q ih jh=>exact and_congr (ih u v S (matches_mono h (le_max_left ..))) (jh u v S (matches_mono h (le_max_right ..)))
  | comp t p _ _=>
    exact atom_correct u v S _ _ _ _ (h.1 _ (by simp only [support];omega)) (h.1 _ (by simp only [support];omega))
      (h.1 _ (by simp only [support];omega)) (h.2 _ (by simp only [support];omega))
  | prec t p _ ih=>
    simp only [lower,lowerBinder,Second.eval]
    split
    · simp only [Pure.eval_all,Pure.eval_imp]
      constructor
      · intro f a
        let g : Element graph:=Element.vertex (Arithmetic.index (numberNode a))
        have good : Good g a:=vertex_rep _
        exact (ih _ _ _ (update_num h good)).mp (f g ((guard_correct _ _).mpr ⟨a,by simpa using good⟩))
      · intro f g guard'
        obtain ⟨a,good⟩:=(guard_correct _ _).mp guard'
        rw [update_self] at good
        exact (ih _ _ _ (update_num h good)).mpr (f a)
    · simp only [Pure.eval_all]
      constructor
      · intro f A
        exact (ih _ _ _ (update_set h (representsSet_correct A))).mp (f (representsSet A))
      · intro f g
        exact (ih _ _ _ (update_set (g:=g) h (A:={a|Reads g a}) (fun _=>Iff.rfl))).mpr (f _)

def guards : ℕ→C
  | 0=>top
  | k+1=>conj (guardCode (numName k)) (guards k)

theorem guards_correct (u : ℕ→Element graph) (k : ℕ) :
    Pure.eval u (guards k) ↔ ∀j<k,∃a,Good (u (numName j)) a := by
  induction k with
  | zero=>simp [guards,top,Pure.eval]
  | succ k ih=>
    change (Pure.eval u (guardCode (numName k)) ∧ Pure.eval u (guards k)) ↔ _
    rw [guard_correct,ih]
    constructor
    · intro h j hj;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact h.2 j lt
      · exact h.1
    · intro h;exact ⟨h k (Nat.lt_succ_self _),fun j hj=>h j (Nat.lt_succ_of_lt hj)⟩

/-- Truth under universal closure, a total convention on formula codes. -/
def arithmeticTruth (p : C) := ∀v S,Second.eval v S p
def groupTruth (G : Type*) [Group G] (p : C) := ∀v : ℕ→G,Pure.eval v p
def lowerClosed (p : C) := imp (guards (support p)) (lower p)

theorem lowerClosed_correct (p : C) : arithmeticTruth p ↔ groupTruth (Element graph) (lowerClosed p) := by
  constructor
  · intro f u
    apply (Pure.eval_imp ..).mpr;intro ok
    have H:=(guards_correct _ _).mp ok
    let v (n : ℕ) := if l:n<support p then (H n l).choose else 0
    let S (n : ℕ) := {a | Reads (u (setName n)) a}
    exact (lower_correct p u v S ⟨fun j l=>by simpa [v,l] using (H j l).choose_spec,fun _ _ _=>Iff.rfl⟩).mpr (f v S)
  · intro f v S
    let u (j : ℕ) : Element graph:=if j%2=0 then Element.vertex (Arithmetic.index (numberNode (v (j/2)))) else representsSet (S (j/2))
    have good (j : ℕ) : Good (u (numName j)) (v j) := by simpa [u,numName] using (vertex_rep (R:=graph) (Arithmetic.index (numberNode (v j))))
    have read (j a : ℕ) : Reads (u (setName j)) a ↔ a∈S j := by simpa [u,setName,show (2*j+1)/2=j by omega] using representsSet_correct (S j) a
    exact (lower_correct p u v S ⟨fun j _=>good j,fun j _=>read j⟩).mp
      ((Pure.eval_imp ..).mp (f u) ((guards_correct ..).mpr (fun j _=>⟨_,good j⟩)))

end ProfiniteGraph.Coding
