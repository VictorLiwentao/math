module
public import SolvedProblems.BallierSteinGrowth
public import SolvedProblems.BallierSteinGrowthEnumeration
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Inv

@[expose] public section
namespace BallierStein.Growth
open Function
universe u

/-- Effective presentation of a finite-base stage, including its old generator. -/
structure Table extends Stage.{u} where
  [enumK : FinEnum K]
  [decC : DecidablePred (· ∈ C)]
  [decD : DecidablePred (· ∈ D)]
  a : K
attribute [instance] Table.enumK Table.decC Table.decD

structure Retainer (s : Table.{u}) where
  P : Type u
  [groupP : Group P]
  [enumP : FinEnum P]
  base : s.K →* P
  time : P
  rel : ∀ c : s.C, time * base (c:s.K) = base (s.theta c : s.K)*time
attribute [instance] Retainer.groupP Retainer.enumP

def Retainer.hom {s : Table.{u}} (p : Retainer s) : s.H →* p.P :=
  HNNExtension.lift p.base p.time p.rel

def Retainer.prod {s : Table.{u}} (p q : Retainer s) : Retainer s where
  P := p.P × q.P
  base := p.base.prod q.base
  time := (p.time,q.time)
  rel c := Prod.ext (p.rel c) (q.rel c)
def Retainer.trivial (s : Table.{u}) : Retainer s where
  P := PUnit
  base := 1
  time := 1
  rel _ := rfl

/-- Enumerating the finite regular-action extensions has a decidable success test. -/
def grows (s : Table.{u}) (T : Equiv.Perm (s.K × Bool)) : Prop :=
  (∀ c : s.C, T * regular s.K (c:s.K) = regular s.K (s.theta c : s.K)*T) ∧
    ∃ k : s.K, ∀ l : s.K, regular s.K l ≠ T * regular s.K k * T⁻¹

instance (s : Table.{u}) (T : Equiv.Perm (s.K × Bool)) : Decidable (grows s T) := by
  unfold grows; infer_instance

theorem exists_grows (s : Table.{u}) : ∃ T,grows s T := by
  obtain ⟨e,he⟩ := intertwiner s.C s.D s.theta
  let T := time s.C e
  have hrel (c : s.C) : T * regular s.K (c:s.K) = regular s.K (s.theta c : s.K)*T := by
    ext ⟨x,b⟩ : 1
    change time s.C e ((c:s.K)*x,b) = ((s.theta c : s.K)*(time s.C e (x,b)).1,(time s.C e (x,b)).2)
    simp only [time_apply,he]
    rw [s.C.mul_mem_cancel_left c.2]
  obtain ⟨k,hk⟩ : ∃ k : s.K, k ∉ s.C := by
    by_contra! h
    exact s.proper (eq_top_iff.mpr (fun x _ => h x))
  refine ⟨T,hrel,k,fun l h=>?_⟩
  have h' : regular s.K l * T = T * regular s.K k := by rw [h]; simp [mul_assoc]
  have eq := congrArg (fun z : Equiv.Perm (s.K × Bool) => (z (1,false)).2) h'
  change (time s.C e (1,false)).2 = (time s.C e (k*1,false)).2 at eq
  simp [time_apply,hk] at eq

instance enumBool : FinEnum Bool := FinEnum.ofNodupList [false,true]
  (fun b => by cases b <;> simp) (by decide)
instance permEnum {α : Type u} [FinEnum α] : FinEnum (Equiv.Perm α) :=
  FinEnum.ofNodupList (permsOfList (FinEnum.toList α))
    (fun _ => mem_permsOfList_of_mem (fun x _ => FinEnum.mem_toList x))
    (nodup_permsOfList (FinEnum.nodup_toList))

/-- Unlike classical choice this extracts the first member of a fixed enumeration. -/
def first {α : Type u} [FinEnum α] (p : α → Prop) [DecidablePred p] (ex : ∃ x,p x) :
    {x // p x} :=
  (FinEnum.toList {x // p x}).head (by
    obtain ⟨x,hx⟩ := ex
    exact List.ne_nil_of_mem (FinEnum.mem_toList (⟨x,hx⟩ : {x // p x})))

def stablePermutation (s : Table.{u}) := first (grows s) (exists_grows s)

structure Successor (s : Table.{u}) (p : Retainer s) extends Extension s.toStage p.hom where
  [enumNext : FinEnum next.K]
  [decNextC : DecidablePred (· ∈ next.C)]
  [decNextD : DecidablePred (· ∈ next.D)]
  [enumQ : FinEnum Q]
attribute [instance] Successor.enumNext Successor.decNextC Successor.decNextD Successor.enumQ
attribute [instance] Extension.groupQ Extension.finiteQ

def Successor.nextTable {s : Table.{u}} {p : Retainer s} (z : Successor s p) : Table.{u} where
  toStage := z.next
  a := z.embed s.a
def Successor.keep {s : Table.{u}} {p : Retainer s} (z : Successor s p) : Retainer z.nextTable where
  P := z.Q
  base := z.quotient.comp z.next.base
  time := z.quotient z.next.t
  rel := fun (c : z.next.C) => by
    change z.quotient z.next.t * z.quotient (z.next.base c.val) = z.quotient (z.next.base (z.next.theta c).val) * z.quotient z.next.t
    simpa only [map_mul] using congrArg z.quotient (HNNExtension.t_mul_of (φ := z.next.theta) c)

theorem Successor.keep_hom {s : Table.{u}} {p : Retainer s} (z : Successor s p) :
    z.keep.hom = z.quotient := by
  apply HNNExtension.hom_ext
  · exact MonoidHom.ext fun x => HNNExtension.lift_of (φ := z.next.theta)
      z.keep.base z.keep.time z.keep.rel x
  · exact HNNExtension.lift_t (φ := z.next.theta) z.keep.base z.keep.time z.keep.rel

@[instance_reducible] def rangeMem {G V : Type*} [Group G] [Group V] [Fintype G] [DecidableEq V] (f : G →* V) :
    DecidablePred (·∈f.range) := fun y=>decidable_of_iff (∃ x, f x = y) Iff.rfl

/-- The canonical finite generators for the full image of an HNN stage. -/
def imageGenerators (s : Stage) [FinEnum s.K] {V : Type*} [Group V] [DecidableEq V]
    (r : s.H →* V) := insert (r s.t) ((Finset.univ : Finset s.K).image (r.comp s.base))

theorem imageClosure (s : Stage) [FinEnum s.K] {V : Type*} [Group V] [DecidableEq V]
    (r : s.H →* V) :
    Subgroup.closure (↑(imageGenerators s r) : Set V) = r.range := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with eq|hx
    · exact eq ▸ ⟨s.t,rfl⟩
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨s.base k,rfl⟩
  · rintro _ ⟨x,rfl⟩
    induction x using HNNExtension.induction_on with
    | of k => exact Subgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
    | t => exact Subgroup.subset_closure (Finset.mem_insert_self ..)
    | mul x y hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
    | inv x hx => rw [map_inv]; exact Subgroup.inv_mem _ hx

def pairGenerators {K V : Type*} [Group K] [Group V] [Fintype K] [DecidableEq V] (f g : K →* V) :=
  (Finset.univ.image f) ∪ (Finset.univ.image g)

theorem pairClosure {K V : Type*} [Group K] [Group V] [Fintype K] [DecidableEq V] (f g : K →* V) :
    Subgroup.closure (↑(pairGenerators f g) : Set V) = f.range ⊔ g.range := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact (le_sup_left : f.range≤_) ⟨k,rfl⟩
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact (le_sup_right : g.range≤_) ⟨k,rfl⟩
  · apply sup_le
    · rintro _ ⟨k,rfl⟩
      exact Subgroup.subset_closure (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
    · rintro _ ⟨k,rfl⟩
      exact Subgroup.subset_closure (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))

/-- One executable successor step on a finite marked table and a finite quotient to retain. -/
def next (s : Table.{u}) (p : Retainer s) : Successor s p := by
  let W := stablePermutation s
  let σ := HNNExtension.lift (regular s.K) W.val W.property.1
  have base : σ.comp s.base = regular s.K := by
    ext k : 1; simp [σ,Stage.base]
  have inj : Injective (σ.comp s.base) := base ▸ regular_injective
  have escapes : ∃ k, σ (s.t * s.base k * s.t⁻¹) ∉ (σ.comp s.base).range := by
    obtain ⟨k,hk⟩ := W.property.2
    refine ⟨k,?_⟩
    rw [base]
    rintro ⟨l,h⟩
    exact hk l (by simpa [σ,Stage.t,Stage.base] using h)
  let z := assemble s.toStage p.hom σ inj escapes
  let ρ := σ.prod p.hom
  let U := ρ.range
  let us := ρ s.t :: (FinEnum.toList s.K).map (ρ.comp s.base)
  have useed : {g | g∈us} = (imageGenerators s.toStage ρ : Set _) := by
    ext x; simp [us,imageGenerators]
  let enumU : FinEnum U := enumGenerated us U (by rw [useed]; exact imageClosure s.toStage ρ)
  letI : FinEnum U := enumU
  let f := ρ.rangeRestrict.comp s.base
  let g := (MulAut.conj (ρ.rangeRestrict s.t)).toMonoidHom.comp f
  let B := f.range ⊔ g.range
  let bs := (FinEnum.toList s.K).map f ++ (FinEnum.toList s.K).map g
  have bseed : {x | x∈bs} = (pairGenerators f g : Set _) := by
    ext y; simp [bs,pairGenerators]
  let enumB : FinEnum B := enumGenerated bs B (by rw [bseed]; exact pairClosure f g)
  let F := f.codRestrict B (fun x => (le_sup_left : f.range≤B) ⟨x,rfl⟩)
  let T := g.codRestrict B (fun x => (le_sup_right : g.range≤B) ⟨x,rfl⟩)
  letI : FinEnum B := enumB
  exact { toExtension := z, enumNext := enumB, decNextC := rangeMem F, decNextD := rangeMem T, enumQ := enumU }

end BallierStein.Growth
