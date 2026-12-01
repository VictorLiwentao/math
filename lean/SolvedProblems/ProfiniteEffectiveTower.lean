module

public import SolvedProblems.ProfiniteEffectiveCoordinates
public import SolvedProblems.ProfiniteFiniteTables

@[expose] public section
namespace ProfiniteGraph.Effective
variable (R : ℕ→ℕ→Bool)

/-- Finite table with explicit mixed-radix numbering of every group element. -/
def table (n : ℕ) : Table := by
  let e:=numbering R n
  exact ⟨size R n,e 1,fun x y=>e (e.symm x*e.symm y),fun x=>e (e.symm x)⁻¹,
    by intros;simp [mul_assoc],by intros;simp,by intros;simp,by intros;simp⟩

def number (n : ℕ) : Stage R n ≃* (table R n).Carrier := by
  let e:=numbering R n
  exact {toEquiv:=e,map_mul':=fun x y=>by change e (x*y)=e (e.symm (e x)*e.symm (e y));simp}

def tower : Tower where
  table:=table R
  bond n:=(number R n).toMonoidHom.comp ((GraphTower.restrict (Rel R) (Nat.le_succ n)).comp (number R (n+1)).symm.toMonoidHom)
  onto n:=(number R n).surjective.comp ((GraphTower.restrict_surjective _ _).comp (number R (n+1)).symm.surjective)

def transport : GraphTower.paths (Rel R) ≃* (tower R).limit where
  toFun x:=⟨fun n=>number R n (x.val n),fun n=>by
    change number R n (GraphTower.restrict _ _ ((number R _).symm (number R _ (x.val (n+1)))))=number R n (x.val n)
    rw [MulEquiv.symm_apply_apply,x.property n]⟩
  invFun x:=⟨fun n=>(number R n).symm (x.val n),fun n=>by
    apply (number R n).injective
    exact (x.property n).trans (MulEquiv.apply_symm_apply _ _).symm⟩
  left_inv x:=by apply Subtype.ext;funext n;exact MulEquiv.symm_apply_apply ..
  right_inv x:=by apply Subtype.ext;funext n;exact MulEquiv.apply_symm_apply ..
  map_mul' x y:=by apply Subtype.ext;funext n;exact map_mul (number R n) _ _

noncomputable def equiv : Element (Rel R) ≃* (tower R).limit :=
  (GraphTower.graph_is_limit _).trans (transport R)

end ProfiniteGraph.Effective
