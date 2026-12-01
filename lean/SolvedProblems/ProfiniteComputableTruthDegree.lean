module

public import SolvedProblems.ProfiniteTowerTruthCompiler

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Coding
open Function Second Encodable Denumerable
variable {T : Tower}

theorem pathGuards_correct (P : TablePrograms T) (v S) (H : P.Graphs S) (k : ℕ) :
    Second.eval v S (pathGuards k) ↔ ∀j<k,IsPath (T:=T) (S (pathName j)) := by
  induction k with
  | zero=>simp [pathGuards,top,Second.eval]
  | succ k ih=>
    rw [pathGuards,eval_conj,path_correct P v S H,ih]
    constructor
    · intro h j lt;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
      · exact h.2 j l
      · exact h.1
    · intro h;exact ⟨h _ (Nat.lt_succ_self _),fun j l=>h j (Nat.lt_succ_of_lt l)⟩

theorem program_certificate (P : TablePrograms T) (pf : ∀i,Primrec (P.function i)) :
    ∃p : C,∀v S,Second.eval v S p ↔ P.Graphs S := by
  choose f F using fun i : Fin 5=>definable_primitive_graph (pf i) i.val
  refine ⟨conj (f 0) (conj (f 1) (conj (f 2) (conj (f 3) (f 4)))),?_⟩
  intro v S;simp only [eval_conj,F]
  constructor
  · rintro ⟨a,b,c,d,e⟩ j;fin_cases j <;> assumption
  · intro h;exact ⟨h 0,h 1,h 2,h 3,h 4⟩

def upperClosed (certificate p : C) := imp (conj certificate (pathGuards (groupSupport p))) (upper p)

theorem upperClosed_correct (P : TablePrograms T) {c : C} (cert : ∀v S,Second.eval v S c ↔ P.Graphs S) (p : C) :
    groupTruth T.limit p ↔ arithmeticTruth (upperClosed c p) := by
  constructor
  · intro f v S
    apply (Second.eval_imp ..).mpr
    rintro ⟨cok,gok⟩
    have H:=(cert _ _).mp cok
    have paths:=(pathGuards_correct P v S H _).mp gok
    let u (j : ℕ) : T.limit := if hj:j<groupSupport p then (paths j hj).choose else 1
    have M : PathMatches S u (groupSupport p) := fun j hj=>by simpa [u,hj] using (paths j hj).choose_spec
    exact (upper_correct P p v S u H M).mpr (f u)
  · intro f u
    let v : ℕ→ℕ:=fun _=>0
    let S (j : ℕ) := if hj:j<5 then graphSet (P.function ⟨j,hj⟩) else graphSet (coord (u (j-5)))
    have H : P.Graphs S:=fun i=>by simp [S,i.isLt,graphSet_ok]
    have M (j : ℕ) : Graph (S (pathName j)) (coord (u j)) := by simp [S,pathName,graphSet_ok]
    have gok:=(pathGuards_correct P v S H (groupSupport p)).mpr (fun j _=>⟨_,M j⟩)
    exact (upper_correct P p v S u H (fun j _=>M j)).mp ((Second.eval_imp ..).mp (f v S) ⟨(cert _ _).mpr H,gok⟩)

/-- Coherent paths of every primitive-recursively presented tower give a
uniform second-order arithmetic interpretation of its pure group theory. -/
theorem tower_theory_reduction (h : T.HasPrimitiveRecursivePresentation) : groupTruth T.limit ≤₀ arithmeticTruth := by
  obtain ⟨P,pf⟩:=TablePrograms.exists_programs h
  obtain ⟨c,cert⟩:=program_certificate P pf
  exact ⟨upperClosed c,(prim_imp.comp (Nat.Partrec.Code.primrec₂_pair.comp (Primrec.const c) (prim_pathGuards.comp prim_groupSupport)) prim_upper).to_comp,
    upperClosed_correct P cert⟩

theorem number_reduction {P Q : C→Prop} (h : P ≤₀ Q) : (fun n : ℕ=>P (label n)) ≤₀ (fun n : ℕ=>Q (label n)) := by
  obtain ⟨f,F,ok⟩:=h
  refine ⟨fun n=>val (f (label n)),Primrec.encode.to_comp.comp (F.comp (Primrec.ofNat C).to_comp),?_⟩
  intro n;simpa [label,val,ofNat_encode] using ok (label n)

/-- On ordinary natural-number Gödel codes, truth in full second-order
arithmetic and the pure first-order theory of one computable tower have
exactly the same many-one degree. -/
theorem computable_tower_truth_degree : ∃T : Tower,T.HasPrimitiveRecursivePresentation ∧
    ManyOneEquiv (fun n : ℕ=>arithmeticTruth (label n)) (fun n : ℕ=>groupTruth T.limit (label n)) := by
  obtain ⟨T,H,lower⟩:=computable_tower_hardness
  exact ⟨T,H,number_reduction lower,number_reduction (tower_theory_reduction H)⟩

end ProfiniteGraph.Coding
