module

public import SolvedProblems.ProfiniteRecursiveGraphs
public import SolvedProblems.ProfiniteComputableArithmeticTower

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Coding
open Function Second

structure TablePrograms (T : Tower) where
  multiply : ℕ→ℕ
  inverse : ℕ→ℕ
  bond : ℕ→ℕ
  product_ok : ∀n (a b : (T.table n).Carrier),multiply (Nat.pair n (Nat.pair a.val b.val))=(a*b).val
  inv_ok : ∀n (a : (T.table n).Carrier),inverse (Nat.pair n a.val)=a⁻¹.val
  bond_ok : ∀n (a : (T.table (n+1)).Carrier),bond (Nat.pair n a.val)=(T.bond n a).val

namespace TablePrograms
variable {T : Tower}
def function (P : TablePrograms T) : Fin 5→ℕ→ℕ := ![fun n=>(T.table n).size,fun n=>(T.table n).unit.val,P.multiply,P.inverse,P.bond]

theorem exists_programs (h : T.HasPrimitiveRecursivePresentation) : ∃P : TablePrograms T,∀i,Primrec (P.function i) := by
  obtain ⟨size,unit,⟨m,hm,M⟩,⟨i,hi,I⟩,⟨d,hd,D⟩⟩:=h
  let P : TablePrograms T:=⟨fun z=>m (z.unpair.1,z.unpair.2.unpair),fun z=>i z.unpair.1 z.unpair.2,fun z=>d z.unpair.1 z.unpair.2,
    by intro n a b;simp only [Nat.unpair_pair];exact M n a b,by intro n a;simp only [Nat.unpair_pair];exact I n a,by intro n a;simp only [Nat.unpair_pair];exact D n a⟩
  refine ⟨P,fun j=>?_⟩
  fin_cases j
  · exact size
  · exact unit
  · exact hm.comp ((Primrec.fst.comp Primrec.unpair).pair (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  · exact hi.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  · exact hd.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

def Graphs (P : TablePrograms T) (S : ℕ→Set ℕ) := ∀i : Fin 5,Graph (S i.val) (P.function i)
theorem Graphs.update {P : TablePrograms T} {S : ℕ→Set ℕ} (h : P.Graphs S) (j) (X : Set ℕ) :
    P.Graphs (Function.update S (5+j) X) := by
  intro i;rw [update_of_ne (show i.val≠5+j by have:=i.isLt;omega)];exact h i

end TablePrograms

/-- The formula recognizes the graphs of all coherent finite-coordinate paths. -/
def pathCode (s : ℕ) : C :=
  let n:=var 0;let a:=var 1;let b:=var 2
  let total:=allN 0 (exN 1 (atGraph s n a))
  let unique:=allN 0 (allN 1 (allN 2 (imp (conj (atGraph s n a) (atGraph s n b)) (equal a b))))
  let bounded:=allN 0 (allN 1 (imp (atGraph s n a) (exN 2 (conj (atGraph 0 n b) (ltc 1 2 3)))))
  let coherent:=allN 0 (allN 1 (allN 2 (imp (conj (atGraph s (add n .one) a) (atGraph s n b)) (atGraph 4 (pair n a) b))))
  conj total (conj unique (conj bounded coherent))

def coord {T : Tower} (x : T.limit) (n : ℕ) := (x.val n).val

def IsPath {T : Tower} (X : Set ℕ) := ∃x : T.limit,Graph X (coord x)

theorem path_correct {T : Tower} (P : TablePrograms T) (v S) (H : P.Graphs S) (s : ℕ) :
    Second.eval v S (pathCode s) ↔ IsPath (T:=T) (S s) := by
  have sz : Graph (S 0) (fun n=>(T.table n).size):=H 0
  have bond : Graph (S 4) P.bond:=H 4
  unfold pathCode
  simp only [eval_conj,eval_allN,eval_exN,eval_imp,eval_atGraph,eval_equal,Expr.eval,Op.eval,sz _ _,bond _ _,
    eval_ltc _ _ 1 2 3 (by decide) (by decide),Function.update_self,Function.update_of_ne (by decide : (0:ℕ)≠1),
    Function.update_of_ne (by decide : (0:ℕ)≠2),Function.update_of_ne (by decide : (1:ℕ)≠2),exists_eq_left']
  constructor
  · rintro ⟨total,unique,bounded,coh⟩
    let a (n : ℕ):=(total n).choose
    have mem (n) : Nat.pair n (a n)∈S s := (total n).choose_spec
    let f (n : ℕ) : (T.table n).Carrier:=⟨a n,bounded n _ (mem n)⟩
    have eq (n : ℕ) : T.bond n (f (n+1))=f n := by
      apply Fin.ext
      exact (P.bond_ok n (f (n+1))).symm.trans (coh n _ _ ⟨mem _,mem _⟩)
    refine ⟨⟨f,eq⟩,fun n b=>⟨fun hb=>unique n _ _ ⟨mem n,hb⟩,?_⟩⟩
    rintro rfl;exact mem n
  · rintro ⟨x,G⟩
    refine ⟨fun n=>⟨coord x n,(G _ _).mpr rfl⟩,fun n a b ⟨ha,hb⟩=>((G _ _).mp ha).symm.trans ((G _ _).mp hb),?_,?_⟩
    · intro n a ha;rw [←(G _ _).mp ha];exact (x.val n).isLt
    · intro n a b ⟨ha,hb⟩;rw [←(G _ _).mp ha,←(G _ _).mp hb];change P.bond (Nat.pair n (x.val (n+1)).val)=(x.val n).val
      rw [P.bond_ok]
      exact congrArg Fin.val (x.property n)

end ProfiniteGraph.Coding
