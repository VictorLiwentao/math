module

public import SolvedProblems.ProfiniteArithmeticPaths
public import SolvedProblems.ProfiniteComputableTruthHardness

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Coding
open Function Second Nat.Partrec
variable {T : Tower}

def pathName (j : ℕ) := 5+j
def useOutput (i : ℕ) (p : C) := exN 1 (conj (eqc 1 i) p)
theorem eval_useOutput (v S i p) (hi : i≠1) :
    Second.eval v S (useOutput i p) ↔ Second.eval (update v 1 (v i)) S p := by simp [useOutput,update_of_ne hi]

def productTerm (p q : C) := exN 2 (exN 3 (conj (useOutput 2 p) (conj (useOutput 3 q)
  (atGraph 2 (pair (var 0) (pair (var 2) (var 3))) (var 1)))))

def inverseTerm (p : C) := exN 2 (conj (useOutput 2 p) (atGraph 3 (pair (var 0) (var 2)) (var 1)))

def termCode : C→C
  | .comp t _=>atGraph (pathName (val t)) (var 0) (var 1)
  | .pair t u=>productTerm (termCode t) (termCode u)
  | .rfind' t=>inverseTerm (termCode t)
  | _=>atGraph 1 (var 0) (var 1)

def termSupport : C→ℕ
  | .comp t _=>val t+1 | .pair a b=>max (termSupport a) (termSupport b)
  | .rfind' a=>termSupport a | _=>0

def PathMatches (S : ℕ→Set ℕ) (u : ℕ→T.limit) (k : ℕ) := ∀j<k,Graph (S (pathName j)) (coord (u j))
theorem PathMatches.mono {S u k l} (h : PathMatches (T:=T) S u k) (hl : l≤k) : PathMatches S u l :=
  fun j hj=>h j (lt_of_lt_of_le hj hl)

theorem term_correct (P : TablePrograms T) (t : C) (v S) (u : ℕ→T.limit) (H : P.Graphs S) (h : PathMatches S u (termSupport t)) :
    Second.eval v S (termCode t) ↔ coord (Pure.term u t) (v 0)=v 1 := by
  have unit : Graph (S 1) (fun n=>(T.table n).unit.val):=H 1
  have prod : Graph (S 2) P.multiply:=H 2
  have inv : Graph (S 3) P.inverse:=H 3
  induction t generalizing v with
  | zero | succ | left | right | prec _ _ _ _=>exact (eval_atGraph ..).trans (unit _ _)
  | comp t x _ _=>exact (eval_atGraph ..).trans (h (val t) (Nat.lt_succ_self _) _ _)
  | pair t z ih jh=>
    have I:=fun w=>ih w (h.mono (le_max_left ..))
    have J:=fun w=>jh w (h.mono (le_max_right ..))
    simp only [termCode,productTerm,eval_exN,eval_conj,eval_useOutput _ _ _ _ (by decide : 2≠1),
      eval_useOutput _ _ _ _ (by decide : 3≠1),eval_atGraph,Expr.eval,Op.eval,I,J,prod _ _]
    simp only [update_self,update_of_ne (by decide : (0:ℕ)≠1),update_of_ne (by decide : (0:ℕ)≠2),
      update_of_ne (by decide : (0:ℕ)≠3),update_of_ne (by decide : (1:ℕ)≠2),update_of_ne (by decide : (1:ℕ)≠3),
      update_of_ne (by decide : (2:ℕ)≠3)]
    constructor
    · rintro ⟨_,_,rfl,rfl,e⟩;rw [coord,coord,P.product_ok] at e;exact e
    · intro e;refine ⟨_,_,rfl,rfl,?_⟩;rw [coord,coord,P.product_ok];exact e
  | rfind' t ih=>
    simp only [termCode,inverseTerm,eval_exN,eval_conj,eval_useOutput _ _ _ _ (by decide : 2≠1),ih _ h,
      eval_atGraph,Expr.eval,Op.eval,inv _ _,update_self,update_of_ne (by decide : (0:ℕ)≠1),
      update_of_ne (by decide : (0:ℕ)≠2),update_of_ne (by decide : (1:ℕ)≠2),exists_eq_left'];rw [coord,P.inv_ok];rfl

def groupEquality (p q : C) := allN 0 (allN 1 (iffCode p q))
def upperBinder (j : ℕ) (p : C) := allS (pathName j) (imp (pathCode (pathName j)) p)

def upper : C→C
  | .succ=>top
  | .comp t z=>groupEquality (termCode t) (termCode z)
  | .pair p q=>conj (upper p) (upper q)
  | .rfind' p=>neg (upper p)
  | .prec j p=>upperBinder (val j) (upper p)
  | _=>bottom

def groupSupport : C→ℕ
  | .comp t z=>max (termSupport t) (termSupport z)
  | .pair p q=>max (groupSupport p) (groupSupport q)
  | .rfind' p | .prec _ p=>groupSupport p
  | _=>0

theorem PathMatches.extend {S u k} (h : PathMatches (T:=T) S u k) {j X g} (hx : Graph X (coord g)) :
    PathMatches (update S (pathName j) X) (update u j g) k := by
  intro i hi;by_cases e:i=j
  · subst i;simpa using hx
  · simpa [e,show pathName i≠pathName j by unfold pathName;omega] using h i hi

theorem upper_correct (P : TablePrograms T) (p : C) (v S) (u : ℕ→T.limit) (H : P.Graphs S) (h : PathMatches S u (groupSupport p)) :
    Second.eval v S (upper p) ↔ Pure.eval u p := by
  induction p generalizing u S with
  | zero | succ | left | right=>rfl
  | rfind' p ih=>exact not_congr (ih S u H h)
  | pair p q ih jh=>exact and_congr (ih S u H (h.mono (le_max_left ..))) (jh S u H (h.mono (le_max_right ..)))
  | comp t z _ _=>
    simp only [upper,groupEquality,eval_allN,eval_iffCode,term_correct P t _ _ u H (h.mono (le_max_left ..)),
      term_correct P z _ _ u H (h.mono (le_max_right ..)),update_self,update_of_ne (by decide : (0:ℕ)≠1),Pure.eval]
    constructor
    · intro f
      apply Subtype.ext;funext n;apply Fin.ext;exact ((f n _).mp rfl).symm
    · rintro e;rw [e];simp
  | prec j p _ ih=>
    simp only [upper,upperBinder,eval_allS,eval_imp]
    constructor
    · intro w g
      let X:=graphSet (coord g)
      have hx:Graph X (coord g):=graphSet_ok _
      have H':=H.update (val j) X
      have path:Second.eval v (update S (pathName (val j)) X) (pathCode (pathName (val j))) :=
        (path_correct P _ _ H' _).mpr ⟨g,by simpa [pathName] using hx⟩
      exact (ih _ _ H' (h.extend hx)).mp (w X path)
    · intro w X xp
      have H':=H.update (val j) X
      obtain ⟨g,hx⟩:=(path_correct P _ _ H' _).mp xp
      simp only [pathName,update_self] at hx
      exact (ih _ _ H' (h.extend hx)).mpr (w g)

end ProfiniteGraph.Coding
