module

public import SolvedProblems.ProfiniteGraphTower
public import SolvedProblems.ProfinitePureSentences
public import Mathlib.Topology.Constructions
public import Mathlib.Order.KonigLemma

@[expose] public section
noncomputable section
namespace ProfiniteGraph
/-- A finite multiplication table on an initial segment of the naturals. -/
structure Table where
  size : ℕ
  unit : Fin size
  product : Fin size→Fin size→Fin size
  inverse : Fin size→Fin size
  assoc : ∀x y z,product (product x y) z=product x (product y z)
  left_unit : ∀x,product unit x=x
  right_unit : ∀x,product x unit=x
  cancel : ∀x,product (inverse x) x=unit

namespace Table
def Carrier (T : Table) := Fin T.size
instance (T : Table) : Group T.Carrier where
  one:=T.unit
  mul:=T.product
  inv:=T.inverse
  mul_assoc:=T.assoc
  one_mul:=T.left_unit
  mul_one:=T.right_unit
  inv_mul_cancel:=T.cancel
instance (T : Table) : Fintype T.Carrier := inferInstanceAs (Fintype (Fin T.size))
instance (T : Table) : DecidableEq T.Carrier := inferInstanceAs (DecidableEq (Fin T.size))

def ofFinite (G : Type) [Group G] [Finite G] : Table := by
  letI := Fintype.ofFinite G
  let e:=Fintype.equivFin G
  exact ⟨Fintype.card G,e 1,fun x y=>e (e.symm x*e.symm y),fun x=>e (e.symm x)⁻¹,
    by intros;simp [mul_assoc],by intros;simp,by intros;simp,by intros;simp⟩

def number (G : Type) [Group G] [Finite G] : G ≃* (ofFinite G).Carrier := by
  letI := Fintype.ofFinite G
  let e:=Fintype.equivFin G
  exact {toEquiv:=e,map_mul':=fun x y=>by change e (x*y)=e (e.symm (e x)*e.symm (e y));simp}

end Table
/-- Each finite stage in the presentation carries a specified surjective bonding map. -/
structure Tower where
  table : ℕ→Table
  bond : ∀n,(table (n+1)).Carrier →* (table n).Carrier
  onto : ∀n,Function.Surjective (bond n)

namespace Tower
def Link := (A : Table) × (B : Table) × (A.Carrier→B.Carrier)
instance : TopologicalSpace Link := ⊥
instance : DiscreteTopology Link := ⟨rfl⟩
def link (T : Tower) (n : ℕ) : Link := ⟨T.table (n+1),T.table n,T.bond n⟩
/-- Basic observations are the exact finite tables and bonding maps at finitely many levels. -/
instance : TopologicalSpace Tower := TopologicalSpace.induced link inferInstance

def limit (T : Tower) : Subgroup (∀n,(T.table n).Carrier) where
  carrier:={x|∀n,T.bond n (x (n+1))=x n}
  one_mem' n:=map_one _
  mul_mem' {x y} hx hy n:=by simpa [map_mul,hx n,hy n]
  inv_mem' {x} hx n:=by simpa [map_inv,hx n]

def satisfies (T : Tower) (φ : GFormula 0) := φ.eval (Fin.elim0 : Fin 0→T.limit)

def graph (R : ℕ→ℕ→Prop) : Tower where
  table n:=Table.ofFinite (GraphTower.G R n)
  bond n:=(Table.number _).toMonoidHom.comp ((GraphTower.restrict R (Nat.le_succ n)).comp (Table.number _).symm.toMonoidHom)
  onto n:=(Table.number _).surjective.comp ((GraphTower.restrict_surjective R _).comp (Table.number _).symm.surjective)

def transport (R : ℕ→ℕ→Prop) : GraphTower.paths R ≃* (graph R).limit where
  toFun x:=⟨fun n=>Table.number _ (x.val n),fun n=>by
    change Table.number _ (GraphTower.restrict R _ ((Table.number _).symm (Table.number _ (x.val (n+1)))))=Table.number _ (x.val n)
    rw [MulEquiv.symm_apply_apply,x.property n]⟩
  invFun x:=⟨fun n=>(Table.number _).symm (x.val n),fun n=>by
    apply (Table.number _).injective
    exact (x.property n).trans (MulEquiv.apply_symm_apply _ _).symm⟩
  left_inv x:=by apply Subtype.ext;funext n;exact MulEquiv.symm_apply_apply .. 
  right_inv x:=by apply Subtype.ext;funext n;exact MulEquiv.apply_symm_apply .. 
  map_mul' x y:=by apply Subtype.ext;funext n;exact map_mul (Table.number _) _ _

def graph_equiv (R : ℕ→ℕ→Prop) : Element R ≃* (graph R).limit :=
  (GraphTower.graph_is_limit R).trans (transport R)

end Tower
end ProfiniteGraph
