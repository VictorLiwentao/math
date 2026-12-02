module
public import SolvedProblems.PowerLociEventActions
public import Mathlib.Order.BoundedOrder.Lattice
@[expose] public section
noncomputable section
namespace PowerLoci
open Function Classical Finset
variable {B C : Type*} [PartialOrder B] [BoundedOrder B] [PartialOrder C] [BoundedOrder C]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ : B→ℝ} {ν : C→ℝ}

def single (i : ι) (x : B) : ι→B := fun j => if j=i then x else ⊥
@[simp] theorem single_at (i : ι) (x : B) : single i x i=x := by simp [single]
@[simp] theorem single_off {i j : ι} (ne : j≠i) (x : B) : single i x j=⊥ := by simp [single,ne]
theorem single_mono (i : ι) {x y : B} (h : x≤y) : single i x ≤ single i y := by intro j; by_cases eq : j=i <;> simp [single,eq,h]
theorem single_le_at (i : ι) (f : ι→B) : single i (f i) ≤ f := by intro j; by_cases e : j=i <;> simp [single,e]
theorem le_single_iff {i : ι} {f : ι→B} (h : f≤single i ⊤) : f=single i (f i) := by
  funext j
  by_cases e : j=i
  · simp [single,e]
  · have le : f j≤⊥ := by simpa [single,e] using h j
    simpa [single,e] using le_antisymm le bot_le
theorem single_mass (μ0 : μ ⊥=0) (i : ι) (x : B) : meanMass μ (single i x)=(Fintype.card ι:ℝ)⁻¹*μ x := by
  simp [meanMass,single,apply_ite μ,μ0]

def FixedAtom (T : B→B) (a : B) := a≠⊥ ∧ T a=a ∧ ∀ b,T b=b → b≤a → b=⊥ ∨ b=a

theorem map_fixed_atom {T : B→B} {U : C→C} (e : Iso μ ν) (inter : ∀ x,e (T x)=U (e x))
    {a : B} (atom : FixedAtom T a) : FixedAtom U (e a) := by
  refine ⟨fun h => atom.1 (e.toOrderIso.injective (h.trans e.toOrderIso.map_bot.symm)),by rw [←inter,atom.2.1],?_⟩
  intro b hb le
  have fx : T (e.reverse b)=e.reverse b := by
    apply e.toOrderIso.injective
    change e (T (e.reverse b))=e (e.reverse b); rw [inter,e.apply_reverse,hb]
  have below : e.reverse b≤a := e.toOrderIso.le_iff_le.mp (by simpa using le)
  rcases atom.2.2 _ fx below with eq | eq
  · left; rw [←e.apply_reverse b,eq]; exact e.toOrderIso.map_bot
  · right; rw [←e.apply_reverse b,eq]

theorem diagonal_single (F : ι→Aut μ) (i : ι) (x : B) : diagonal F (single i x)=single i (F i x) := by
  funext j; rw [diag_apply]
  by_cases eq : j=i
  · subst j; simp
  · simp only [single_off eq]; exact (F j).toOrderIso.map_bot

theorem canonical_atom [Nontrivial B] (F : ι→Aut μ) (erg : ∀ i,Ergodic (F i)) (i : ι) :
    FixedAtom (diagonal F) (single i ⊤) := by
  refine ⟨fun eq => top_ne_bot (α:=B) (by simpa using congrFun eq i),?_,?_⟩
  · rw [diagonal_single]; change single i ((F i).toOrderIso ⊤)=_; rw [(F i).toOrderIso.map_top]
  · intro b fixed le
    have shape := le_single_iff le
    rcases erg i (b i) (congrFun fixed i) with h | h
    · left; rw [shape,h]; funext j; simp [single]
    · right; rw [shape,h]

theorem all_atoms [Nontrivial B] (F : ι→Aut μ) (erg : ∀ i,Ergodic (F i)) {a : ι→B}
    (ha : FixedAtom (diagonal F) a) : ∃ i,a=single i ⊤ := by
  obtain ⟨i,hi⟩ : ∃ i,a i≠⊥ := by
    by_contra! none; exact ha.1 (funext none)
  have top := (erg i (a i) (congrFun ha.2.1 i)).resolve_left hi
  have ci := canonical_atom F erg i
  have le := single_le_at i a
  rw [top] at le
  exact ⟨i,((ha.2.2 _ ci.2.1 le).resolve_left ci.1).symm⟩

theorem single_index_injective [Nontrivial B] : Injective (fun i : ι => single i (⊤:B)) := by
  intro i j h
  by_contra ne
  have eq := congrFun h i
  simpa [single,ne] using eq

end PowerLoci
