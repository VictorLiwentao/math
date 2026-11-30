module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Abel
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Data.Fintype.List
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
noncomputable section

section
namespace CompatibleBracket

/-- Ordered bracket monomials on n generators, with k possible brackets. -/
inductive Word (n k : ℕ) where
  | letter : Fin n → Word n k
  | br : Fin k → Word n k → Word n k → Word n k
  deriving DecidableEq

namespace Word
variable {n k : ℕ}

def letters : Word n k → List (Fin n)
  | letter i => [i]
  | br _ x y => letters x ++ letters y

def brackets : Word n k → List (Fin k)
  | letter _ => []
  | br c x y => c :: brackets x ++ brackets y

def height : Word n k → ℕ
  | letter _ => 0
  | br _ x y => max (height x) (height y) + 1

theorem height_lt_letters (w : Word n k) : w.height < w.letters.length := by
  induction w with
  | letter => simp [height,letters]
  | br c x y hx hy =>
    simp only [height, letters, List.length_append]
    omega

def rename (p : Equiv.Perm (Fin n)) : Word n k → Word n k
  | letter i => letter (p i)
  | br c x y => br c (rename p x) (rename p y)

@[simp] theorem rename_id (w : Word n k) : w.rename 1 = w := by
  induction w <;> simp_all [rename]
@[simp] theorem rename_mul (a b : Equiv.Perm (Fin n)) (w : Word n k) :
    w.rename (a*b) = (w.rename b).rename a := by
  induction w <;> simp_all [rename]
@[simp] theorem letters_rename (p : Equiv.Perm (Fin n)) (w : Word n k) :
    (w.rename p).letters = w.letters.map p := by induction w <;> simp_all [letters,rename]
@[simp] theorem brackets_rename (p : Equiv.Perm (Fin n)) (w : Word n k) :
    (w.rename p).brackets = w.brackets := by induction w <;> simp_all [brackets,rename]
@[simp] theorem height_rename (p : Equiv.Perm (Fin n)) (w : Word n k) :
    (w.rename p).height = w.height := by induction w <;> simp_all [height,rename]

/-- Finite enumeration by tree height. -/
def pool (n k : ℕ) : ℕ → Finset (Word n k)
  | 0 => Finset.univ.image letter
  | h+1 => Finset.univ.image letter ∪
    Finset.univ.biUnion (fun c => (pool n k h).biUnion fun x =>
      (pool n k h).image fun y => br c x y)

@[simp] theorem mem_pool (w : Word n k) (h : ℕ) : w ∈ pool n k h ↔ w.height ≤ h := by
  induction h generalizing w with
  | zero => cases w <;> simp [pool,height]
  | succ h ih =>
    cases w <;> simp [pool,height,ih]

/-- Each generator occurs once; the number of brackets of each color is prescribed. -/
def Multilinear (μ : Fin k → ℕ) (w : Word n k) : Prop :=
  w.letters.length = n ∧ (∀ i, w.letters.count i = 1) ∧ ∀ c, w.brackets.count c = μ c

instance (μ : Fin k → ℕ) (w : Word n k) : Decidable (Multilinear μ w) := by
  unfold Multilinear
  infer_instance

theorem multilinear_rename (p : Equiv.Perm (Fin n)) {μ : Fin k → ℕ} {w : Word n k}
    (hw : Multilinear μ w) : Multilinear μ (w.rename p) := by
  refine ⟨by simpa using hw.1, fun i => ?_, by simpa using hw.2.2⟩
  rw [letters_rename, ← p.apply_symm_apply i, List.count_map_of_injective _ _ p.injective]
  exact hw.2.1 _

def words (n : ℕ) (μ : Fin k → ℕ) : Finset (Word n k) :=
  (pool n k n).filter (Multilinear μ)

@[simp] theorem mem_words {μ : Fin k → ℕ} {w : Word n k} :
    w ∈ words n μ ↔ Multilinear μ w := by
  rw [words, Finset.mem_filter, mem_pool]
  exact ⟨And.right, fun h => ⟨by have := height_lt_letters w; rw [h.1] at this; omega, h⟩⟩

/-- The diagonal Jacobi identity together with its polarizations for all bracket colors. -/
def polarized (a b : Fin k) (x y z : Word n k) : List (Word n k) :=
  [br a x (br b y z), br a y (br b z x), br a z (br b x y),
   br b x (br a y z), br b y (br a z x), br b z (br a x y)]

def rootJacobi (c : Fin k) (x : Word n k) : Word n k → List (List (Word n k))
  | letter _ => []
  | br d u v => [polarized c d x u v]

/-- All skew-symmetry and polarized Jacobi substitutions at one node of a word.
The case of equal colors gives twice Jacobi, over the rationals. -/
def rewrites : Word n k → List (List (Word n k))
  | letter _ => []
  | br c x y =>
    [[br c x y,br c y x]] ++
    rootJacobi c x y ++
    (rewrites x).map (List.map (fun x' => br c x' y)) ++
    (rewrites y).map (List.map (fun y' => br c x y'))

theorem map_polarized (p : Equiv.Perm (Fin n)) (a b : Fin k) (x y z : Word n k) :
    (polarized a b x y z).map (rename p) =
      polarized a b (rename p x) (rename p y) (rename p z) := rfl

theorem rootJacobi_rename (p : Equiv.Perm (Fin n)) (c : Fin k) (x y : Word n k) :
    rootJacobi c (rename p x) (rename p y) = (rootJacobi c x y).map (List.map (rename p)) := by
  cases y <;> rfl

theorem rewrites_rename (p : Equiv.Perm (Fin n)) (w : Word n k) :
    (w.rename p).rewrites = w.rewrites.map (List.map (rename p)) := by
  induction w with
  | letter i => rfl
  | br c x y hx hy =>
    simp [rename,rewrites,hx,hy, List.map_map,Function.comp_def,rootJacobi_rename]

end Word
end CompatibleBracket
end

section
namespace CompatibleBracket
open Module LinearMap Submodule

section Elimination
variable {ι : Type} [DecidableEq ι]
abbrev Row (ι : Type) := ι → ℚ

/-- Eliminate the first nonzero coordinate of the given pivot vector. -/
def cancel (coordinates : List ι) (v : Row ι) : Row ι →ₗ[ℚ] Row ι :=
  match coordinates.find? (fun i => decide (v i ≠ 0)) with
  | none => LinearMap.id
  | some i => LinearMap.id - (LinearMap.proj i).smulRight ((v i)⁻¹ • v)

theorem cancel_self (cs : List ι) (covers : ∀ i, i ∈ cs) (v : Row ι) :
    cancel cs v v = 0 := by
  unfold cancel
  split
  next he =>
    apply funext
    intro j
    have := (List.find?_eq_none.mp he) j (covers j)
    simpa using this
  next i he =>
    have hv : v i ≠ 0 := by simpa using List.find?_some he
    simp [smul_smul, hv]

theorem cancel_difference (cs : List ι) (v w : Row ι) :
    ∃ a : ℚ, w - cancel cs v w = a • v := by
  unfold cancel
  split
  next => exact ⟨0, by simp⟩
  next i _ => exact ⟨w i * (v i)⁻¹, by simp [smul_smul]⟩

/-- Successively eliminate a finite list of relation vectors. -/
def reduceRows (cs : List ι) : List (Row ι) → Row ι →ₗ[ℚ] Row ι
  | [] => LinearMap.id
  | r :: rs =>
    let f := reduceRows cs rs
    (cancel cs (f r)).comp f

def relations (rs : List (Row ι)) : Submodule ℚ (Row ι) := span ℚ {x | x ∈ rs}

theorem reduce_kills (cs : List ι) (covers : ∀ i, i ∈ cs) (rs : List (Row ι)) :
    relations rs ≤ LinearMap.ker (reduceRows cs rs) := by
  apply Submodule.span_le.mpr
  intro x hx
  change x ∈ rs at hx
  change reduceRows cs rs x = 0
  induction rs with
  | nil => simp at hx
  | cons r rs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cancel_self cs covers _
    · simp [reduceRows, ih hx]

theorem reduce_congr (cs : List ι) (rs : List (Row ι)) (x : Row ι) :
    x - reduceRows cs rs x ∈ relations rs := by
  induction rs generalizing x with
  | nil => simp [reduceRows]
  | cons r rs ih =>
    let f := reduceRows cs rs
    have hle : relations rs ≤ relations (r :: rs) :=
      Submodule.span_mono (fun _ h => List.mem_cons_of_mem _ h)
    have hr : r ∈ relations (r :: rs) := subset_span (List.mem_cons_self ..)
    have hv : f r ∈ relations (r :: rs) := by
      have h := (relations (r :: rs)).sub_mem hr (hle (ih r))
      simpa [f] using h
    obtain ⟨a, ha⟩ := cancel_difference cs (f r) (f x)
    have h := (relations (r :: rs)).add_mem (hle (ih x))
      ((relations (r :: rs)).smul_mem a hv)
    rw [← ha] at h
    simpa [reduceRows, f] using h

variable [Fintype ι]

/-- Any linear action preserving the relation span induces a map on the presented space.
Its trace is obtained from arithmetic on the original coordinate columns alone. -/
theorem trace_presented (cs : List ι) (covers : ∀ i, i ∈ cs) (rs : List (Row ι))
    (f : Row ι →ₗ[ℚ] Row ι) (hf : relations rs ≤ (relations rs).comap f) :
    trace ℚ _ ((relations rs).mapQ (relations rs) f hf) =
      ∑ i : ι, reduceRows cs rs (f (Pi.single i 1)) i := by
  let R := relations rs
  let s := R.liftQ (reduceRows cs rs) (reduce_kills cs covers rs)
  let q := R.mapQ R f hf
  have hsec : R.mkQ.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := R.mkQ_surjective y
    change R.mkQ (reduceRows cs rs x) = R.mkQ x
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact R.neg_mem_iff.mp (by simpa using reduce_congr cs rs x)
  have he : (s.comp q).comp R.mkQ = (reduceRows cs rs).comp f := by ext; rfl
  have hq : R.mkQ.comp (s.comp q) = q := by rw [← LinearMap.comp_assoc, hsec]; rfl
  change trace ℚ _ q = _
  calc
    _ = trace ℚ _ ((s.comp q).comp R.mkQ) := (congrArg (trace ℚ _) hq.symm).trans (trace_comp_comm' (s.comp q) R.mkQ)
    _ = _ := by
      rw [he, trace_eq_matrix_trace ℚ (Pi.basisFun ℚ ι)]
      simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- The character on a generated relation subspace is computed by the complementary
elimination operator. This is used for the classical Young-symmetrizer left ideal. -/
theorem trace_generated (cs : List ι) (covers : ∀ i, i ∈ cs) (rs : List (Row ι))
    (f : Row ι →ₗ[ℚ] Row ι) (hf : relations rs ≤ (relations rs).comap f) :
    trace ℚ _ (f.restrict hf) =
      ∑ i : ι, (f (Pi.single i 1) - reduceRows cs rs (f (Pi.single i 1))) i := by
  let R := relations rs
  let D := LinearMap.id (R:=ℚ) (M:=Row ι) - reduceRows cs rs
  let P := D.codRestrict R (reduce_congr cs rs)
  let F : R →ₗ[ℚ] R := f.restrict (fun _ hx => hf hx)
  have hsec : P.comp R.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val - reduceRows cs rs x.val = x.val
    rw [show reduceRows cs rs x.val = 0 from reduce_kills cs covers rs x.property, sub_zero]
  have he : R.subtype.comp (P.comp f) = D.comp f := rfl
  have hfix : (P.comp f).comp R.subtype = F := by
    rw [LinearMap.comp_assoc]
    change P.comp (R.subtype.comp F) = F
    rw [← LinearMap.comp_assoc, hsec]
    rfl
  change trace ℚ _ F = _
  calc
    _ = trace ℚ _ (R.subtype.comp (P.comp f)) :=
      (congrArg (trace ℚ _) hfix.symm).trans (trace_comp_comm' R.subtype (P.comp f))
    _ = _ := by
      rw [he, trace_eq_matrix_trace ℚ (Pi.basisFun ℚ ι)]
      simp [D, Matrix.trace]

end Elimination
end CompatibleBracket
end

section
namespace CompatibleBracket
open LinearMap Module Representation

variable {G U V : Type} [Group G] [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
variable (ρ : Representation ℚ G U) (σ : Representation ℚ G V)

noncomputable def repTrace [FiniteDimensional ℚ U] (p : G) : ℚ := trace ℚ U (ρ p)

def fixedSpace : Submodule ℚ V where
  carrier := {v | ∀ g, σ g v = v}
  zero_mem' _ := by simp
  add_mem' hx hy g := by simp [hx g,hy g]
  smul_mem' c x hx g := by simp [hx g]

theorem fixedHom (f : U →ₗ[ℚ] V) :
    (∀ g : G, σ g ∘ₗ f ∘ₗ ρ g⁻¹ = f) ↔ ρ.IsIntertwiningMap σ f := by
  refine ⟨fun hf => ⟨fun g x => ?_⟩, fun hf g => ?_⟩
  · specialize hf g
    nth_rewrite 1 [← hf]
    simp
  · ext x
    simp [hf.isIntertwining]

def invariantMaps : fixedSpace (linHom ρ σ) ≃ₗ[ℚ] IntertwiningMap ρ σ where
  toFun f := f.val.intertwiningMap_of_isIntertwiningMap ρ σ
    ((fixedHom ρ σ f.val).mp f.property).isIntertwining
  map_add' _ _ := IntertwiningMap.ext_iff.mpr rfl
  map_smul' _ _ := IntertwiningMap.ext_iff.mpr rfl
  invFun g := ⟨g.toLinearMap,(fixedHom ρ σ g.toLinearMap).mpr ⟨g.isIntertwining⟩⟩

variable [Fintype G]

noncomputable def averaging : Module.End ℚ V := (Fintype.card G : ℚ)⁻¹ • ∑ g, σ g

theorem averaging_proj : LinearMap.IsProj (fixedSpace σ) (averaging σ) := by
  have nz : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro x h
    change σ h ((averaging σ) x) = (averaging σ) x
    simp only [averaging,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
    simp only [← Module.End.mul_apply,← map_mul]
    rw [(Group.mulLeft_bijective h).sum_comp (fun g => σ g x)]
  · intro x hx
    change ∀ g, σ g x = x at hx
    simp [averaging,LinearMap.sum_apply,hx,← Nat.cast_smul_eq_nsmul ℚ _ x,smul_smul,nz]

theorem trace_pairing [FiniteDimensional ℚ U] [FiniteDimensional ℚ V] :
    (Module.finrank ℚ (IntertwiningMap ρ σ) : ℚ) =
      (Nat.card G : ℚ)⁻¹ * ∑ g : G, repTrace σ g * repTrace ρ g⁻¹ := by
  rw [← (invariantMaps ρ σ).finrank_eq, ← (averaging_proj (linHom ρ σ)).trace]
  simp only [averaging,Fintype.card_eq_nat_card,map_smul,map_sum,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let E := Representation.Equiv.dualTensorHom ρ σ
  rw [← E.conj_apply_self, trace_conj']
  change trace ℚ _ (TensorProduct.map _ _) = _
  rw [trace_tensorProduct']
  change trace ℚ _ ((ρ g⁻¹).dualMap) * _ = _
  change trace ℚ _ (Module.Dual.transpose (ρ g⁻¹)) * trace ℚ _ (σ g) = _
  rw [trace_transpose']
  exact mul_comm _ _

end CompatibleBracket
end

section
namespace CompatibleBracket
open Module LinearMap Submodule
variable {n k : ℕ} (μ : Fin k → ℕ)

abbrev Monomial (n : ℕ) (μ : Fin k → ℕ) := ↥(Word.words n μ)

def relabel (p : Equiv.Perm (Fin n)) (t : Monomial n μ) : Monomial n μ :=
  ⟨t.val.rename p, Word.mem_words.mpr (Word.multilinear_rename p (Word.mem_words.mp t.property))⟩

@[simp] theorem relabel_one (t : Monomial n μ) : relabel μ 1 t = t :=
  Subtype.ext (Word.rename_id _)

@[simp] theorem relabel_mul (a b : Equiv.Perm (Fin n)) (t : Monomial n μ) :
    relabel μ (a*b) t = relabel μ a (relabel μ b t) := Subtype.ext (Word.rename_mul ..)

def action (p : Equiv.Perm (Fin n)) : Row (Monomial n μ) →ₗ[ℚ] Row (Monomial n μ) where
  toFun x t := x (relabel μ p⁻¹ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def wordRepresentation : Representation ℚ (Equiv.Perm (Fin n)) (Row (Monomial n μ)) where
  toFun := action μ
  map_one' := by ext x t; simp [action]
  map_mul' a b := by ext x t; simp [action, Module.End.mul_apply]

/-- All basis coordinates in the indicated multidegree. -/
noncomputable def coordinates (n : ℕ) (μ : Fin k → ℕ) : List (Monomial n μ) := Finset.univ.toList

@[simp] theorem mem_coordinates (t : Monomial n μ) : t ∈ coordinates n μ := by
  simp [coordinates]

def relationRow (ts : List (Word n k)) : Row (Monomial n μ) :=
  fun t => ts.count t.val

/-- A finite list of integer rows presenting the homogeneous multilinear component. -/
noncomputable def presentation (n : ℕ) (μ : Fin k → ℕ) : List (Row (Monomial n μ)) :=
  (coordinates n μ).flatMap fun t => (t.val.rewrites).map (relationRow μ)

theorem rename_injective (p : Equiv.Perm (Fin n)) : Function.Injective (Word.rename (k:=k) p) := by
  intro a b h
  have eq := congrArg (Word.rename p⁻¹) h
  simpa [← Word.rename_mul] using eq

theorem action_relation (p : Equiv.Perm (Fin n)) (ts : List (Word n k)) :
    action μ p (relationRow μ ts) = relationRow μ (ts.map (Word.rename p)) := by
  ext t
  change (ts.count (t.val.rename p⁻¹) : ℚ) = ((ts.map (Word.rename p)).count t.val : ℚ)
  have eq := List.count_map_of_injective ts (Word.rename p) (rename_injective p) (t.val.rename p⁻¹)
  simpa [← Word.rename_mul] using congrArg (Nat.cast (R:=ℚ)) eq.symm

theorem action_preserves (p : Equiv.Perm (Fin n)) :
    relations (presentation n μ) ≤ (relations (presentation n μ)).comap (action μ p) := by
  apply Submodule.span_le.mpr
  intro r hr
  change r ∈ (coordinates n μ).flatMap _ at hr
  rcases List.mem_flatMap.mp hr with ⟨t, _, hr⟩
  rcases List.mem_map.mp hr with ⟨terms, hterms, rfl⟩
  apply subset_span
  change action μ p (relationRow μ terms) ∈ (coordinates n μ).flatMap _
  rw [action_relation]
  apply List.mem_flatMap.mpr
  refine ⟨relabel μ p t, mem_coordinates .., ?_⟩
  apply List.mem_map.mpr
  refine ⟨_, ?_, rfl⟩
  change terms.map (Word.rename p) ∈ (t.val.rename p).rewrites
  rw [Word.rewrites_rename]
  exact List.mem_map_of_mem hterms

/-- The free multilinear k-compatible-bracket Lie component in multidegree μ, presented by
skew-symmetry and polarized Jacobi at every internal node. -/
abbrev LiePiece (n : ℕ) (μ : Fin k → ℕ) :=
  Row (Monomial n μ) ⧸ relations (presentation n μ)

noncomputable def lieRepresentation : Representation ℚ (Equiv.Perm (Fin n)) (LiePiece n μ) :=
  (wordRepresentation μ).quotient (relations (presentation n μ)) (action_preserves μ)

theorem action_single (p : Equiv.Perm (Fin n)) (t : Monomial n μ) :
    action μ p (Pi.single t 1) = Pi.single (relabel μ p t) 1 := by
  ext s
  change (Pi.single t 1 : Row (Monomial n μ)) (relabel μ p⁻¹ s) = (Pi.single (relabel μ p t) 1 : Row (Monomial n μ)) s
  have h : relabel μ p⁻¹ s = t ↔ s = relabel μ p t := by
    constructor
    · intro h; simpa [← relabel_mul] using congrArg (relabel μ p) h
    · rintro rfl; simp [← relabel_mul]
  by_cases he : s = relabel μ p t
  · simp [he, ← relabel_mul]
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne (mt h.mp he)]

/-- Finite arithmetic formula: sum one reduced permutation column per bracket word. -/
noncomputable def value (p : Equiv.Perm (Fin n)) : ℚ :=
  ∑ t : Monomial n μ, reduceRows (coordinates n μ) (presentation n μ) (Pi.single (relabel μ p t) 1) t

theorem character_formula (p : Equiv.Perm (Fin n)) :
    repTrace (lieRepresentation μ) p = value μ p := by
  change trace ℚ _ ((relations (presentation n μ)).mapQ _ (action μ p) (action_preserves μ p)) = _
  rw [trace_presented (coordinates n μ) (mem_coordinates μ) (presentation n μ) (action μ p)]
  simp [value,action_single]

/-- The same finite formula gives the intertwiner dimension for any test representation;
for an absolutely irreducible rational Specht module this is its multiplicity. -/
theorem multiplicity_formula {U : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (ρ : Representation ℚ (Equiv.Perm (Fin n)) U) :
    (Module.finrank ℚ (Representation.IntertwiningMap ρ (lieRepresentation μ)) : ℚ) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ)⁻¹ *
        ∑ p : Equiv.Perm (Fin n), value μ p * repTrace ρ p⁻¹ := by
  rw [trace_pairing, ← funext (character_formula μ)]

end CompatibleBracket
end

section
namespace CompatibleBracket
open Module LinearMap Submodule
variable {n k : ℕ}

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

/-- The row and column of each letter in a fixed labelled tableau. For a partition λ,
take the cells of its Young diagram in row-reading order. -/
structure Tableau (n : ℕ) where
  row : Fin n → ℕ
  column : Fin n → ℕ

def stabilizerSet (label : Fin n → ℕ) : Finset (Sym n) :=
  Finset.univ.filter (fun g => ∀ i, label (g i) = label i)

/-- Column antisymmetrization times row symmetrization in the rational group algebra. -/
def youngElement (T : Tableau n) : Row (Sym n) :=
  fun g => ∑ c ∈ stabilizerSet T.column, ∑ r ∈ stabilizerSet T.row,
    if c*r = g then ((Equiv.Perm.sign c : ℤˣ) : ℤ) else 0

def leftAction (p : Sym n) : Row (Sym n) →ₗ[ℚ] Row (Sym n) where
  toFun f g := f (p⁻¹*g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def regular (n : ℕ) : Representation ℚ (Sym n) (Row (Sym n)) where
  toFun := leftAction
  map_one' := by ext; simp [leftAction]
  map_mul' a b := by ext; simp [leftAction,Module.End.mul_apply,mul_assoc]

noncomputable def permutations (n : ℕ) : List (Sym n) := Finset.univ.toList

@[simp] theorem mem_permutations (p : Sym n) : p ∈ permutations n := by simp [permutations]

noncomputable def youngRows (T : Tableau n) : List (Row (Sym n)) :=
  (permutations n).map fun p => leftAction p (youngElement T)

theorem young_preserves (T : Tableau n) (p : Sym n) :
    relations (youngRows T) ≤ (relations (youngRows T)).comap (leftAction p) := by
  apply span_le.mpr
  intro x hx
  change x ∈ (permutations n).map _ at hx
  obtain ⟨g,-,rfl⟩ := List.mem_map.mp hx
  apply subset_span
  apply List.mem_map.mpr
  exact ⟨p*g, mem_permutations _, DFunLike.congr_fun ((regular n).map_mul p g) _⟩

/-- The standard rational Young-symmetrizer realization of the Specht module of a tableau. -/
noncomputable def specht (T : Tableau n) :
    Representation ℚ (Sym n) (relations (youngRows T)) :=
  (regular n).subrepresentation _ (young_preserves T)

noncomputable def spechtValue (T : Tableau n) (p : Sym n) : ℚ :=
  ∑ g : Sym n, (leftAction p (Pi.single g 1) -
    reduceRows (permutations n) (youngRows T) (leftAction p (Pi.single g 1))) g

theorem specht_character (T : Tableau n) (p : Sym n) :
    repTrace (specht T) p = spechtValue T p :=
  trace_generated (permutations n) mem_permutations (youngRows T) (leftAction p) (young_preserves T p)

/-- Multiplicity in the actual multilinear quotient for the Specht module of any partition,
via finite rational operations on coloured binary trees and permutations only. -/
theorem specht_multiplicity (μ : Fin k → ℕ) (T : Tableau n) :
    (Module.finrank ℚ (Representation.IntertwiningMap (specht T) (lieRepresentation μ)) : ℚ) =
      (Nat.card (Sym n) : ℚ)⁻¹ * ∑ p : Sym n, value μ p * spechtValue T p⁻¹ := by
  rw [multiplicity_formula]
  simp_rw [specht_character]

end CompatibleBracket
end
