module

public import SolvedProblems.ProfiniteFiniteTables

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Tower
variable (T : Tower)
abbrev Stage (n : ℕ) := (T.table n).Carrier

def down {m n : ℕ} (h : m≤n) : T.Stage n →* T.Stage m :=
  Nat.leRecOn (C:=fun k=>T.Stage k →* T.Stage m) h (fun {k} f=>f.comp (T.bond k)) (MonoidHom.id _)

@[simp] theorem down_refl (n : ℕ) : T.down (le_refl n)=MonoidHom.id _ := by simp [down,Nat.leRecOn_self]
@[simp] theorem down_succ {m n : ℕ} (h : m≤n) :
    T.down (Nat.le_succ_of_le h)=(T.down h).comp (T.bond n) := by exact Nat.leRecOn_succ h _

theorem down_trans {l m n : ℕ} (h : l≤m) (k : m≤n) (x : T.Stage n) :
    T.down h (T.down k x)=T.down (h.trans k) x := by
  induction n,k using Nat.le_induction with
  | base => simp
  | succ n k ih => rw [down_succ T k,down_succ T (h.trans k)];exact ih _

theorem down_onto {m n : ℕ} (h : m≤n) : Function.Surjective (T.down h) := by
  induction n,h using Nat.le_induction with
  | base => simpa using (Function.surjective_id : Function.Surjective (@id (T.Stage m)))
  | succ n h ih => rw [down_succ T h];exact ih.comp (T.onto n)

theorem eval_down (x : T.limit) {m n : ℕ} (h : m≤n) : T.down h (x.val n)=x.val m := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [down_succ T h,MonoidHom.comp_apply,x.property n,ih]

/-- Arbitrarily high finite solutions to a closed, projection-stable condition
give an actual path, without assuming the maps between solution sets are onto. -/
theorem compact_condition (P : ∀n,T.Stage n→Prop) (exists_at : ∀n,∃x,P n x)
    (stable : ∀{m n} (h : m≤n) x,P n x→P m (T.down h x)) :
    ∃x : T.limit,∀n,P n (x.val n) := by
  let A (n : ℕ):={x : T.Stage n // P n x}
  haveI (n : ℕ) : Finite (A n) := inferInstanceAs (Finite {x : T.Stage n // P n x})
  haveI (n : ℕ) : Nonempty (A n) := by obtain ⟨x,hx⟩:=exists_at n;exact ⟨⟨x,hx⟩⟩
  let π {m n : ℕ} (h : m≤n) (x : A n) : A m := ⟨_,stable h x.val x.property⟩
  obtain ⟨s,hs⟩:=exists_seq_forall_proj_of_forall_finite (α:=A) (fun h=>π h)
    (by intro i x;apply Subtype.ext;change T.down (le_refl i) x.val=x.val;simp)
    (by intro i j l h k x;exact Subtype.ext (T.down_trans h k x.val))
    (fun _ _=>Set.toFinite _)
  have coh (n : ℕ) : T.bond n (s (n+1)).val=(s n).val := by
    have H:=congrArg Subtype.val (hs (Nat.le_succ n))
    change T.down (Nat.le_succ n) (s (n+1)).val=(s n).val at H
    simpa only [down_succ T (le_refl n),down_refl,MonoidHom.comp_apply,MonoidHom.id_apply] using H
  exact ⟨⟨fun n=>(s n).val,coh⟩,fun n=>(s n).property⟩

def evalAt (n : ℕ) : T.limit →* T.Stage n where
  toFun x:=x.val n
  map_one':=rfl
  map_mul' _ _:=rfl

theorem eval_onto (m : ℕ) : Function.Surjective (T.evalAt m) := by
  intro v
  let P (n : ℕ) (x : T.Stage n):=∀h:m≤n,T.down h x=v
  have ex (n : ℕ) : ∃x,P n x := by
    by_cases h:m≤n
    · obtain ⟨x,hx⟩:=T.down_onto h v
      exact ⟨x,fun _=>hx⟩
    · exact ⟨1,fun h'=>False.elim (h h')⟩
  obtain ⟨x,hx⟩:=T.compact_condition P ex (fun h x px k=>by rw [T.down_trans k h];exact px _)
  exact ⟨x,by simpa [evalAt] using hx m (le_refl m)⟩

theorem differ_at {x y : T.limit} (ne : x≠y) : ∃ n,x.val n≠y.val n := by
  contrapose! ne;exact Subtype.ext (funext ne)

theorem differ_above {x y : T.limit} {m n : ℕ} (h : m≤n) (ne : x.val m≠y.val m) :
    x.val n≠y.val n := fun eq=>ne ((T.eval_down x h).symm.trans ((congrArg (T.down h) eq).trans (T.eval_down y h)))

end ProfiniteGraph.Tower
