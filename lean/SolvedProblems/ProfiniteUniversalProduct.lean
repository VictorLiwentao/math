module

public import SolvedProblems.ProfiniteClosedSubgroupLimit
public import Mathlib.Basic.Denumerable

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Concrete
open Set Filter TopologicalSpace
open scoped Topology Classical

/-- The group tables on initial segments form a countable family. The algebraic
identities in a table are properties of its encoded operations. -/
abbrev TableData := Σ n,(Fin n) × (Fin n→Fin n→Fin n) × (Fin n→Fin n)
instance : Countable Table := by
  let encode (T : Table) : TableData:=⟨T.size,T.unit,T.product,T.inverse⟩
  have inj : Function.Injective encode := by rintro ⟨n,e,m,i,_,_,_,_⟩ ⟨n',e',m',i',_,_,_,_⟩ eq;cases eq;rfl
  exact inj.countable
def coordinates : ℕ≃ℕ×Table := by
  haveI : Inhabited Table := ⟨Table.ofFinite (Multiplicative (ZMod 2))⟩
  exact Classical.choice inferInstance

def universalTable (i : ℕ) : Table := (coordinates i).2
abbrev Ambient := Product universalTable

/-- Every finite group occurs at infinitely many distinct coordinates of the
fixed countable product. -/
theorem contains_groups (G : Type) [Group G] [Finite G] :
    ∃f : ℕ→ℕ,Function.Injective f ∧ ∀n,Nonempty (G≃*(universalTable (f n)).Carrier) := by
  let f n:=coordinates.symm (n,Table.ofFinite G)
  refine ⟨f,fun n m h=>congrArg Prod.fst (coordinates.symm.injective h),fun n=>?_⟩
  have e : universalTable (f n)=Table.ofFinite G := by simp [universalTable,f]
  rw [e];exact ⟨Table.number G⟩

def readValue (z : Ambient) (n : ℕ) (A : Table) : ℕ := Table.val (z (coordinates.symm (n,A)))
def writeValue (T : Tower) (v : ℕ→ℕ) (i : ℕ) : (universalTable i).Carrier :=
  if (T.table (coordinates i).1)=universalTable i then (universalTable i).get (v (coordinates i).1) else 1

theorem read_write (T : Tower) (v : ℕ→ℕ) (n : ℕ) :
    readValue (writeValue T v) n (T.table n)=Table.val ((T.table n).get (v n)) := by
  classical
  have eq:=coordinates.apply_symm_apply (n,T.table n)
  simp [readValue,writeValue,universalTable]
  exact congrArg (fun A : Table=>Table.val (A.get (v n))) (congrArg Prod.snd eq)

def embed (T : Tower) : T.limit →* Ambient where
  toFun s:=writeValue T (fun n=>Table.val (s.val n))
  map_one':=by
    funext i;classical
    let n:=(coordinates i).1
    have same (B : Table) (h:T.table n=B) :
        B.get (Table.val (1 : (T.table n).Carrier))=1 := by subst B;exact Table.get_val .. 
    dsimp only [writeValue]
    split <;> first | exact same _ ‹_› | rfl
  map_mul' a b:=by
    funext i;classical
    let n:=(coordinates i).1
    have same (B : Table) (h:T.table n=B) :
        B.get (Table.val (a.val n*b.val n))=B.get (Table.val (a.val n))*B.get (Table.val (b.val n)) := by
      subst B;simp
    dsimp only [writeValue,Pi.mul_apply]
    by_cases h : T.table (coordinates i).1=universalTable i
    · simp only [h,ite_true];exact same _ h
    · simp only [h,ite_false,one_mul]

theorem embed_inj (T : Tower) : Function.Injective (embed T) := by
  intro u v eq
  apply Subtype.ext;funext n;apply Table.val_inj.mp
  simpa only [embed,MonoidHom.coe_mk,OneHom.coe_mk,read_write,Table.get_val] using
    congrArg (fun w=>readValue w n (T.table n)) eq

def preimageOrUnit {A B : Table} (f : A.Carrier→B.Carrier) (x : B.Carrier) : A.Carrier :=
  if h : ∃v,f v=x then Classical.choose h else 1

theorem preimage_spec {A B : Table} (f : A.Carrier→B.Carrier) (surj : Function.Surjective f) (x : B.Carrier) :
    f (preimageOrUnit f x)=x := by
  unfold preimageOrUnit
  rw [dif_pos (surj x)]
  exact Classical.choose_spec (surj x)

def picked {A B : Table} (f : A.Carrier→B.Carrier) (x : B.Carrier) (y : A.Carrier) : A.Carrier :=
  if f y=x then y else preimageOrUnit f x

theorem picked_spec {A B : Table} (f : A.Carrier→B.Carrier) (surj : Function.Surjective f)
    (x : B.Carrier) (y : A.Carrier) : f (picked f x y)=x := by
  unfold picked
  split
  · assumption
  · exact preimage_spec f surj x

def chooseLift (l : Tower.Link) (u proposed : ℕ) : ℕ :=
  Table.val (picked l.2.2 (l.2.1.get u) (l.1.get proposed))

def generate (T : Tower) (z : Ambient) : ℕ→ℕ
  | 0=>readValue z 0 (T.table 0)
  | n+1=>chooseLift (T.link n) (generate T z n) (readValue z (n+1) (T.table (n+1)))

theorem valid_lift (T : Tower) (n u p : ℕ) :
    T.bond n ((T.table (n+1)).get (chooseLift (T.link n) u p))=(T.table n).get u := by
  simpa only [chooseLift,Tower.link,Table.get_val] using picked_spec (T.bond n) (T.onto n) ((T.table n).get u) ((T.table (n+1)).get p)

def generatePath (T : Tower) (z : Ambient) : T.limit := ⟨fun n=>(T.table n).get (generate T z n),fun n=>valid_lift ..⟩

theorem generate_all (T : Tower) (x : T.limit) : generatePath T (embed T x)=x := by
  have state (n : ℕ) : generate T (embed T x) n=Table.val (x.val n) := by
    induction n with
    | zero => simpa only [generate,embed,MonoidHom.coe_mk,OneHom.coe_mk,read_write,Table.get_val]
    | succ n ih =>
      rw [generate,ih]
      change chooseLift (T.link n) _ (readValue (writeValue T _) _ _)=_
      rw [read_write,Table.get_val]
      simp only [chooseLift,Tower.link,Table.get_val,picked]
      rw [if_pos (x.property n)]
  apply Subtype.ext;funext n
  change (T.table n).get (generate T (embed T x) n)=_
  rw [state,Table.get_val]

end ProfiniteGraph.Concrete
