module

public import SolvedProblems.ReluFiniteSample

@[expose] public section
namespace ReluClosedness

/-- Finite rational polynomial data with a rational isolating interval. -/
structure RootName where
  count : ℕ
  coefficient : Fin count → ℚ
  lo : ℚ
  hi : ℚ

noncomputable def RootName.value (r : RootName) (x : ℝ) : ℝ := ∑ i, (r.coefficient i : ℝ) * x ^ i.val
def RootName.valid (r : RootName) (x : ℝ) := r.lo < x ∧ x < r.hi ∧ r.value x = 0
def RootName.names (r : RootName) (x : ℝ) := ∀ y,r.valid y ↔ y=x

def Term.power {V} (t : Term V) : ℕ → Term V | 0 => .rat 1 | n+1 => .mul (t.power n) t

@[simp] theorem Term.power_correct {V} (σ : V → ℝ) (t : Term V) (n : ℕ) :
    (t.power n).eval σ = (t.eval σ)^n := by induction n <;> simp_all [power,eval,pow_succ]

def RootName.test {V} (r : RootName) (x : Term V) : Formula V :=
  .conj (.lt (.rat r.lo) x) (.conj (.lt x (.rat r.hi)) (.eq
    (.total (List.ofFn (fun i : Fin r.count => .mul (.rat (r.coefficient i)) (x.power i.val)))) (.rat 0)))

@[simp] theorem RootName.test_correct {V} (r : RootName) (x : Term V) (σ : V → ℝ) :
    (r.test x).holds σ ↔ r.valid (x.eval σ) := by
  simp [test,Formula.holds,Term.eval,valid,value,List.sum_ofFn]

def sampleVar {m d} (i : Fin m) (j : Fin d) : Term (Fin (m*d) ⊕ Empty) :=
  .var (.inl (finProdFinEquiv (i,j)))

def Architecture.algebraicSampleSentence {m d q} (A : Architecture d q) (names : Fin m → Fin d → RootName) : Formula Empty :=
  .ex (m*d) (.conj (Formula.every (List.finRange (m*d)) (fun k =>
    (names (sampleIndex k).1 (sampleIndex k).2).test (.var (.inl k)))) (A.sampleSentence sampleVar))

/-- Given exact rational isolating data for every coordinate, the finite
sample question reduces to a parameter-free real ordered-ring sentence. -/
theorem Architecture.algebraic_sample_correct {m d q} (A : Architecture d q)
    (names : Fin m → Fin d → RootName) (X : Fin m → Fin d → ℝ)
    (hn : ∀ i j,(names i j).names (X i j)) :
    (A.algebraicSampleSentence names).holds Empty.elim ↔ ¬IsClosed (Set.range (A.table X)) := by
  change (∃ u,_ ∧ _) ↔ _
  have cond (u : Fin (m*d) → ℝ) : (Formula.every (List.finRange (m*d)) (fun k =>
    (names (sampleIndex k).1 (sampleIndex k).2).test (.var (Sum.inl k : Fin (m*d) ⊕ Empty)))).holds
    (Sum.elim u Empty.elim) ↔ ∀ k,u k=X (sampleIndex k).1 (sampleIndex k).2 := by
    simp only [Formula.holds_every,List.mem_finRange,forall_const,RootName.test_correct,Term.eval,Sum.elim_inl]
    exact forall_congr' (fun k => hn _ _ (u k))
  constructor
  · rintro ⟨u,nu,bad⟩
    have all := (cond u).mp nu
    have vals : (fun i j => (sampleVar i j).eval (Sum.elim u Empty.elim))=X := by
      funext i j
      simpa [sampleVar,Term.eval,sampleIndex] using all (finProdFinEquiv (i,j))
    simpa only [vals] using (A.finite_sample_nonclosed_iff sampleVar _).mp bad
  · intro bad
    let u := fun k : Fin (m*d) => X (sampleIndex k).1 (sampleIndex k).2
    refine ⟨u,(cond u).mpr (fun _ => rfl),(A.finite_sample_nonclosed_iff _ _).mpr ?_⟩
    have vals : (fun i j => (sampleVar i j).eval (Sum.elim u Empty.elim))=X := by
      funext i j
      change X (sampleIndex (finProdFinEquiv (i,j))).1 (sampleIndex (finProdFinEquiv (i,j))).2=X i j
      rw [show sampleIndex (finProdFinEquiv (i,j))=(i,j) from finProdFinEquiv.symm_apply_apply _]
    simpa only [vals] using bad
end ReluClosedness
