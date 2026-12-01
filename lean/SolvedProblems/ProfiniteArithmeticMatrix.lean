module

public import SolvedProblems.ProfiniteCharacterNames

@[expose] public section
noncomputable section
namespace ProfiniteGraph
abbrev Baire := ℕ→ℕ
namespace Tower
variable (T : Tower)
def encodePath (g : T.limit) (n : ℕ) := Table.val (T.evalAt n g)
def valid (u : Baire) := ∀n,u n<(T.table n).size ∧ T.bondVal n (u (n+1))=u n
theorem encode_valid (g : T.limit) : T.valid (T.encodePath g) := by
  intro n;refine ⟨((T.evalAt n g) : Fin _).isLt,?_⟩
  simp [encodePath,bondVal,linkVal,link,evalAt,g.property n]
def decode (u : Baire) (h : T.valid u) : T.limit :=
  ⟨fun n=>(T.table n).get (u n),fun n=>Table.val_inj.mp (by
    rw [Table.val_get (h n).1];exact (h n).2)⟩
theorem encode_decode (u : Baire) (h : T.valid u) : T.encodePath (T.decode u h)=u :=
  funext fun n=>Table.val_get (h n).1

def belongs (u : Baire) (a : Name) := ¬Commute ((T.table a.1).get (u a.1)) ((T.table a.1).get a.2)
theorem belongs_correct {a : Name} {v : T.limit} (ax : T.Represents 5 a v) (g : T.limit) :
    T.belongs (T.encodePath g) a ↔ ¬Commute g v := by
  rw [belongs,encodePath,Table.get_val,ax.2 g]

theorem borel_valid {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) {u : X→Baire} (cu : Continuous u) :
    BP (fun x=>(F x).valid (u x)) := by
  apply BP.every;intro n
  have read (n : ℕ) : Continuous (fun x=>u x n) := (continuous_apply n).comp cu
  apply BP.both
  · exact BP.observed _ ((read n).prodMk ((cont_table n).comp cf)) (fun z : ℕ×Table=>z.1<z.2.size)
  · exact BP.observed _ ((cont_bondVal cf n (read (n+1))).prodMk (read n)) (fun z : ℕ×ℕ=>z.1=z.2)

theorem borel_belongs {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) {u : X→Baire} (cu : Continuous u) (a : Name) :
    BP (fun x=>(F x).belongs (u x) a) :=
  BP.observed _ ((((cont_table a.1).comp cf)).prodMk ((continuous_apply a.1).comp cu))
    (fun z : Table×ℕ=>¬Commute (z.1.get z.2) (z.1.get a.2))

def interpret : {i j : ℕ}→MFormula i j→(Fin i→Name)→(Fin j→Baire)→Prop
  | _,_,.equal a b,v,_=>T.agree (v a) (v b)
  | _,_,.edge a b,v,_=>T.adjacent (v a) (v b)
  | _,_,.mem a b,v,s=>T.belongs (s b) (v a)
  | _,_,.neg φ,v,s=>¬interpret φ v s
  | _,_,.conj φ ψ,v,s=>interpret φ v s ∧ interpret ψ v s
  | _,_,.allV φ,v,s=>∀a : Name,T.named 5 a→interpret φ (Fin.cons a v) s
  | _,_,.allS φ,v,s=>∀y : Baire,T.valid y→interpret φ v (Fin.cons y s)

theorem interpret_correct {i j n : ℕ} (φ : MFormula i j) (v : Fin i→Fin n) (s : Fin j→Fin n)
    (g : Fin n→T.limit) (A : Fin i→Name) (Y : Fin j→Baire) (hA : ∀a,T.Represents 5 (A a) (g (v a)))
    (hY : ∀b,Y b=T.encodePath (g (s b))) : T.interpret φ A Y ↔ (φ.translate v s).eval g := by
  induction φ generalizing n with
  | equal a b => exact (T.agree_correct (hA a) (hA b)).trans (GFormula.eval_same g (.var (v a)) (.var (v b))).symm
  | edge a b => exact (T.adjacency_correct (hA a) (hA b)).trans (GFormula.eval_edge g (.var (v a)) (.var (v b))).symm
  | mem a b =>
    change T.belongs (Y b) (A a) ↔ ¬Commute (g (s b)) (g (v a))
    rw [hY];exact T.belongs_correct (hA a) _
  | neg φ ih => exact not_congr (ih v s g A Y hA hY)
  | conj φ ψ ih jh => exact and_congr (ih v s g A Y hA hY) (jh v s g A Y hA hY)
  | allV φ ih =>
    simp only [interpret,MFormula.translate,GFormula.eval,GFormula.eval_imp,GFormula.eval_witness,GTerm.eval,Fin.cons_zero]
    have step (a : Name) (u : T.limit) (ok : T.Represents 5 a u) :=
      ih (Fin.cons 0 (Fin.succ ∘ v)) (Fin.succ ∘ s) (Fin.cons u g) (Fin.cons a A) Y
        (by intro k;refine Fin.cases ?_ (fun i=>?_) k <;> simp [ok,hA]) (by intro b;simpa using hY b)
    constructor
    · intro h u wu
      obtain ⟨a,wa,au⟩:=T.has_name wu
      exact (step a u au).mp (h a wa)
    · intro h a wa
      obtain ⟨u,au⟩:=T.has_element wa
      exact (step a u au).mpr (h u au.1)
  | allS φ ih =>
    simp only [interpret,MFormula.translate,GFormula.eval]
    have step (u : T.limit) :=
      ih (Fin.succ ∘ v) (Fin.cons 0 (Fin.succ ∘ s)) (Fin.cons u g) A (Fin.cons (T.encodePath u) Y)
        (by intro k;simpa using hA k) (by intro b;refine Fin.cases ?_ (fun i=>?_) b <;> simp [hY])
    constructor
    · intro h u;exact (step u).mp (h _ (T.encode_valid u))
    · intro h y valid
      simpa only [T.encode_decode] using (step (T.decode y valid)).mpr (h _)

theorem interpret_sentence (φ : MFormula 0 0) : T.interpret φ Fin.elim0 Fin.elim0 ↔ T.satisfies φ.sentence :=
  T.interpret_correct φ _ _ _ _ _ (fun a=>a.elim0) (fun a=>a.elim0)
end Tower

namespace MFormula
inductive Matrix : {i j : ℕ}→MFormula i j→Prop
  | equal {i j} (a b : Fin i) : Matrix (equal (j:=j) a b)
  | edge {i j} (a b : Fin i) : Matrix (edge (j:=j) a b)
  | mem {i j} (a : Fin i) (b : Fin j) : Matrix (mem a b)
  | neg {i j} {φ : MFormula i j} : Matrix φ→Matrix φ.neg
  | conj {i j} {φ ψ : MFormula i j} : Matrix φ→Matrix ψ→Matrix (φ.conj ψ)
  | allV {i j} {φ : MFormula (i+1) j} : Matrix φ→Matrix φ.allV

theorem Matrix.borel {X : Type*} [TopologicalSpace X] {T : X→Tower} (cf : Continuous T)
    {i j : ℕ} {φ : MFormula i j} (hm : Matrix φ) (A : Fin i→Tower.Name) (Y : Fin j→X→Baire)
    (cy : ∀b,Continuous (Y b)) : BP (fun x=>(T x).interpret φ A (fun b=>Y b x)) := by
  induction hm with
  | equal a b => exact Tower.borel_agree cf _ _
  | edge a b => exact Tower.borel_adjacent cf _ _
  | mem a b => exact Tower.borel_belongs cf (cy b) _
  | neg _ ih => exact (ih A Y cy).neg
  | conj _ _ ih jh => exact (ih A Y cy).both (jh A Y cy)
  | allV _ ih =>
    apply BP.every;intro a
    have lhs:=Tower.borel_named cf 5 a
    have rhs:=ih (Fin.cons a A) Y cy
    convert lhs.neg.either rhs using 1
    funext x;apply propext;tauto

end MFormula
end ProfiniteGraph
