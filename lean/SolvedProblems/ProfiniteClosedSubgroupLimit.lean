module

public import SolvedProblems.ProfiniteClosedSubgroupTower

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Concrete
open Set Filter
open scoped Topology
variable {D : ℕ→Table} (H : Code D)

def Code.projectElem (x : H.group) (n : ℕ) : H.project n :=
  ⟨restrict D n x.val,x.val,x.property,rfl⟩

def Code.toLimit : H.group →* H.tower.limit where
  toFun x:=⟨fun n=>Table.number _ (H.projectElem x n),fun n=>by
    change Table.number _ (H.bond n ((Table.number _).symm (Table.number _ _)))=_
    rw [MulEquiv.symm_apply_apply];rfl⟩
  map_one':=by apply Subtype.ext;funext n;exact (Table.number (H.project n)).map_one
  map_mul' x y:=by apply Subtype.ext;funext n;exact (Table.number (H.project n)).map_mul (H.projectElem x n) (H.projectElem y n)

theorem Code.toLimit_inj : Function.Injective H.toLimit := by
  intro x y he
  apply Subtype.ext;funext n
  have h:=congrArg (fun u : H.tower.limit=>(Table.number (H.project (n+1))).symm (u.val (n+1))) he
  change (Table.number _).symm (Table.number _ _)= (Table.number _).symm (Table.number _ _) at h
  simp only [MulEquiv.symm_apply_apply] at h
  exact congrArg (fun a : H.project (n+1)=>a.val (Fin.last n)) h

def Code.stage (s : H.tower.limit) (n : ℕ) : H.project n := (Table.number _).symm (s.val n)
theorem Code.stage_prev (s : H.tower.limit) (n : ℕ) : H.bond n (H.stage s (n+1))=H.stage s n := by
  apply (Table.number _).injective
  exact (s.property n).trans (MulEquiv.apply_symm_apply _ _).symm

theorem Code.stage_coord (s : H.tower.limit) (n : ℕ) (i : Fin n) :
    (H.stage s n).val i=(H.stage s (i.val+1)).val (Fin.last i.val) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · have h:=congrArg (fun a : H.project n=>a.val j) (H.stage_prev s n)
      exact h.trans (ih j)

theorem Code.toLimit_onto : Function.Surjective H.toLimit := by
  intro s
  let x : Product D:=fun i=>(H.stage s (i+1)).val (Fin.last i)
  have hex (n : ℕ) : ∃g : Product D,g∈H.group ∧ restrict D n g=(H.stage s n).val := (H.stage s n).property
  choose g hg co using hex
  have cv : Tendsto g atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr;intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    have p:=congrFun (co n) ⟨i,hn⟩
    exact (p.trans (H.stage_coord s n ⟨i,hn⟩)).symm
  have hx := H.group.isClosed'.mem_of_tendsto cv (Eventually.of_forall hg)
  refine ⟨⟨x,hx⟩,?_⟩
  apply Subtype.ext;funext n
  apply (Table.number (H.project n)).symm.injective
  change (Table.number _).symm (Table.number _ _)=H.stage s n
  rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext;funext i
  exact (H.stage_coord s n i).symm

def Code.equiv : H.group ≃* H.tower.limit := MulEquiv.ofBijective H.toLimit ⟨H.toLimit_inj,H.toLimit_onto⟩

def Code.satisfies (φ : GFormula 0) := φ.eval (Fin.elim0 : Fin 0→H.group)
theorem Code.satisfaction_tower (φ : GFormula 0) : H.satisfies φ ↔ H.tower.satisfies φ := by
  have e : (Fin.elim0 : Fin 0→H.tower.limit)=H.equiv ∘ (Fin.elim0 : Fin 0→H.group) := funext (fun i=>i.elim0)
  change _ ↔ φ.eval Fin.elim0
  rw [e];exact (φ.eval_equiv H.equiv _).symm
end ProfiniteGraph.Concrete
