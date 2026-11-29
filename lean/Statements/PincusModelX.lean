module

public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Order.InitialSeg
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section
noncomputable section
namespace PincusFiniteChoice

section
namespace PincusX
open Set Order Order.PartialIso

/-- Back-and-forth with the prescribed finite partial map as its initial
condition, instead of starting at the empty graph. -/
theorem extend_order (q : Order.PartialIso ℚ ℚ) :
    ∃ e : ℚ ≃o ℚ, ∀ a b, (a,b) ∈ q.val → e a = b := by
  let co : ℚ ⊕ ℚ → Order.Cofinal (Order.PartialIso ℚ ℚ) :=
    Sum.elim (definedAtLeft ℚ) (definedAtRight ℚ)
  let I := Order.idealOfCofinals q co
  let F a := funOfIdeal a I (Order.cofinal_meets_idealOfCofinals q co (.inl a))
  let H b := invOfIdeal b I (Order.cofinal_meets_idealOfCofinals q co (.inr b))
  let e : ℚ ≃o ℚ := OrderIso.ofCmpEqCmp (fun a => (F a).val) (fun b => (H b).val) (fun a b => by
    obtain ⟨r,hr,ha⟩ := (F a).prop
    obtain ⟨s,hs,hb⟩ := (H b).prop
    obtain ⟨m,_,rm,sm⟩ := I.directed _ hr _ hs
    exact m.prop _ (rm ha) _ (sm hb))
  refine ⟨e,?_⟩
  intro a b edge
  obtain ⟨r,hr,ha⟩ := (F a).prop
  obtain ⟨m,_,qm,rm⟩ := I.directed _ (Order.mem_idealOfCofinals q co) _ hr
  exact (eq_iff_eq_of_cmp_eq_cmp (m.prop _ (rm ha) _ (qm edge))).mp rfl

theorem move_one (E : Finset ℚ) (a c : ℚ) (same : ∀ z ∈ E, cmp z a = cmp z c) :
    ∃ f : ℚ ≃o ℚ, (∀ q ∈ E, f q = q) ∧ f a = c := by
  let diag := E.image (fun z => (z,z))
  let pairs := insert (a,c) diag
  have consistent (p) (hp : p ∈ pairs) (s) (hs : s ∈ pairs) : cmp p.1 s.1 = cmp p.2 s.2 := by
    rcases Finset.mem_insert.mp hp with rfl | hp <;> rcases Finset.mem_insert.mp hs with rfl | hs
    · simp
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs; exact cmp_eq_cmp_symm.mp (same z hz)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp; exact same z hz
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
      rfl
  obtain ⟨f,hit⟩ := extend_order ⟨pairs,consistent⟩
  exact ⟨f,fun z hz => hit _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z,hz,rfl⟩)),hit _ _ (Finset.mem_insert_self ..)⟩

theorem fixed_cmp (E : Finset ℚ) (a : ℚ) (e : ℚ ≃o ℚ) (fix : ∀ z ∈ E, e z = z) :
    ∀ z ∈ E, cmp z a = cmp z (e a) := by
  intro z hz
  rcases lt_trichotomy z a with h | rfl | h
  · rw [h.cmp_eq_lt,(fix z hz ▸ e.strictMono h : z < e a).cmp_eq_lt]
  · rw [fix _ hz]
  · rw [h.cmp_eq_gt,(fix z hz ▸ e.strictMono h : e a < z).cmp_eq_gt]

/-- A third rational in the same component of the complement of E and
strictly below both specified points. -/
theorem lower_in_cut {E : Finset ℚ} {a c : ℚ} (out : a ∉ E)
    (same : ∀ z ∈ E, cmp z a = cmp z c) :
    ∃ b : ℚ, b < a ∧ b < c ∧ ∀ z ∈ E, cmp z a = cmp z b := by
  let lo := E.filter (· < a)
  obtain ⟨b,above,below⟩ := Order.exists_between_finsets lo ({a,c} : Finset ℚ) (by
    intro z hz u hu
    obtain ⟨ze,za⟩ := Finset.mem_filter.mp hz
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact za
    · obtain rfl := Finset.mem_singleton.mp hu
      exact (lt_iff_lt_of_cmp_eq_cmp (same z ze)).mp za)
  have ba := below a (Finset.mem_insert_self ..)
  refine ⟨b,ba,below c (by simp),?_⟩
  intro z hz
  rcases lt_trichotomy z a with za | rfl | az
  · exact za.cmp_eq_lt.trans (above z (Finset.mem_filter.mpr ⟨hz,za⟩)).cmp_eq_lt.symm
  · exact False.elim (out hz)
  · exact az.cmp_eq_gt.trans (ba.trans az).cmp_eq_gt.symm

end PincusX
end

section
namespace PincusX
open Set
open scoped Classical

abbrev Atom := ℚ × Bool
def orderLift (f : ℚ ≃o ℚ) : Equiv.Perm Atom := f.toEquiv.prodCongr (Equiv.refl Bool)
def flip (q : ℚ) : Equiv.Perm Atom := Equiv.swap (q,false) (q,true)
def group : Subgroup (Equiv.Perm Atom) := Subgroup.closure (range orderLift ∪ range flip)

def lift (f : ℚ ≃o ℚ) : group := ⟨orderLift f,Subgroup.subset_closure (Or.inl ⟨f,rfl⟩)⟩
def turn (q : ℚ) : group := ⟨flip q,Subgroup.subset_closure (Or.inr ⟨q,rfl⟩)⟩

theorem turn_at (q : ℚ) (b : Bool) : turn q • (q,b) = (q,!b) := by
  change Equiv.swap (q,false) (q,true) (q,b) = _
  cases b <;> simp

theorem turn_off {q t : ℚ} (h : t ≠ q) (b : Bool) : turn q • (t,b) = (t,b) :=
  Equiv.swap_apply_of_ne_of_ne (fun eq => h (congrArg Prod.fst eq)) (fun eq => h (congrArg Prod.fst eq))

theorem lift_apply (f : ℚ ≃o ℚ) (q : ℚ) (b : Bool) : lift f • (q,b) = (f q,b) := rfl

theorem underlying (g : group) : ∃ f : ℚ ≃o ℚ, ∀ (q : ℚ) (b : Bool), (g • (q,b)).1 = f q := by
  obtain ⟨g,hg⟩ := g
  change ∃ f : ℚ ≃o ℚ, ∀ q b, (g (q,b)).1 = f q
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    rcases h with ⟨f,rfl⟩ | ⟨a,rfl⟩
    · exact ⟨f,fun _ _ => rfl⟩
    · refine ⟨OrderIso.refl _,fun q b => ?_⟩
      change (turn a • (q,b)).1 = q
      by_cases h : q = a
      · subst q; rw [turn_at]
      · rw [turn_off h b]
  | one => exact ⟨OrderIso.refl _,fun _ _ => rfl⟩
  | mul g h _ _ pg ph =>
    obtain ⟨f,hf⟩ := pg; obtain ⟨e,he⟩ := ph
    exact ⟨e.trans f,fun q b => (hf (h (q,b)).1 (h (q,b)).2).trans (congrArg f (he q b))⟩
  | inv g _ pg =>
    obtain ⟨f,hf⟩ := pg
    refine ⟨f.symm,fun q b => ?_⟩
    apply f.injective
    rw [f.apply_symm_apply]
    have eq := hf (g.symm (q,b)).1 (g.symm (q,b)).2
    simpa using eq.symm

def Fix (E : Finset ℚ) : Subgroup group where
  carrier := {g | ∀ z ∈ E, ∀ b : Bool, g • (z,b) = (z,b)}
  one_mem' := fun _ _ _ => one_smul _ _
  mul_mem' := fun {g h} hg hh z hz b => by rw [mul_smul,hh z hz,hg z hz]
  inv_mem' := fun {g} hg z hz b => by rw [inv_smul_eq_iff, hg z hz]

theorem fix_mono {E D : Finset ℚ} (h : E ⊆ D) : Fix D ≤ Fix E := fun _ hg z hz => hg z (h hz)

theorem lift_fixes {E : Finset ℚ} {f : ℚ ≃o ℚ} (h : ∀ z ∈ E, f z = z) : lift f ∈ Fix E :=
  fun z hz b => by rw [lift_apply,h z hz]

theorem lift_or_turn {E : Finset ℚ} {a : ℚ} (b : ℚ) (hba : b ≠ a) (g : group)
    (c : ℚ) (cval : ∀ v : Bool, (g • (a,v)).1 = c)
    (e : ℚ ≃o ℚ) (ee : ∀ z ∈ E, e z = z) (eb : e b = b) (ec : e a = c) (out : a ∉ E) :
    ∃ u ∈ Fix (insert b E), ∀ v : Bool, u • (a,v) = g • (a,v) := by
  let bit := (g • (a,false)).2
  have neq : (g • (a,true)).2 ≠ bit := by
    intro h
    have eq := (MulAction.injective g) (Prod.ext ((cval true).trans (cval false).symm) h)
    exact Bool.noConfusion (congrArg Prod.snd eq)
  have liftok : lift e ∈ Fix (insert b E) := lift_fixes (fun z hz =>
    (Finset.mem_insert.mp hz).elim (fun eq => eq ▸ eb) (ee z))
  by_cases flag : bit = true
  · have other : (g • (a,true)).2 = false := Bool.eq_false_iff.mpr (by simpa [flag] using neq)
    refine ⟨lift e * turn a,(Fix _).mul_mem liftok (fun z hz v => turn_off (fun eq =>
      (Finset.mem_insert.mp hz).elim (fun zb => hba (zb.symm.trans eq)) (fun ze => out (eq ▸ ze))) v),?_⟩
    intro v
    rw [mul_smul,turn_at,lift_apply,ec]
    cases v <;> apply Prod.ext <;> first | exact (cval _).symm | exact flag.symm | exact other.symm
  · have zero : bit=false := Bool.eq_false_iff.mpr flag
    have other : (g • (a,true)).2 = true := Bool.eq_true_of_not_eq_false (by simpa [zero] using neq)
    refine ⟨lift e,liftok,?_⟩
    intro v
    rw [lift_apply,ec]
    cases v <;> apply Prod.ext <;> first | exact (cval _).symm | exact zero.symm | exact other.symm

end PincusX
end

section
namespace PincusX
open Set
open scoped Classical

/-- Normality relative to the stabilizer of the original parameters. -/
def NormalOver (N : Subgroup group) (E : Finset ℚ) :=
  ∀ k ∈ Fix E, ∀ g ∈ N, k*g*k⁻¹ ∈ N

/-- Removing one extra supported pair from a relative kernel. Conjugacy
moves that pair to a fresh rational in the same interval. -/
theorem drop_pair {N : Subgroup group} {E : Finset ℚ} {a : ℚ} (normal : NormalOver N E)
    (kernel : Fix (insert a E) ≤ N) : Fix E ≤ N := by
  classical
  by_cases out : a ∈ E
  · simpa [Finset.insert_eq_of_mem out] using kernel
  intro g hg
  obtain ⟨f,cover⟩ := underlying g
  have fixed (z : ℚ) (hz : z ∈ E) : f z = z := by
    have h := cover z false
    rwa [hg z hz false,eq_comm] at h
  have same := fixed_cmp E a f fixed
  obtain ⟨b,ba,bc,cut⟩ := lower_in_cut out same
  obtain ⟨k,ke,kab⟩ := move_one E a b cut
  let t := lift k
  have te : t ∈ Fix E := lift_fixes ke
  have kFix : Fix (insert b E) ≤ N := by
    intro v hv
    have inE : t⁻¹*v*t ∈ Fix E := (Fix E).mul_mem ((Fix E).mul_mem ((Fix E).inv_mem te)
      (fix_mono (Finset.subset_insert ..) hv)) te
    have vFix : t⁻¹*v*t ∈ Fix (insert a E) := by
      intro z hz w
      rcases Finset.mem_insert.mp hz with eq | old
      · subst z
        have moved : t • (a,w) = (b,w) := by rw [lift_apply,kab]
        rw [mul_smul,mul_smul,moved,hv b (Finset.mem_insert_self ..),← moved,inv_smul_smul]
      · exact inE z old w
    have result := normal t te _ (kernel vFix)
    simpa [mul_assoc] using result
  have newcut (z : ℚ) (hz : z ∈ insert b E) : cmp z a = cmp z (f a) := by
    rcases Finset.mem_insert.mp hz with rfl | old
    · exact ba.cmp_eq_lt.trans bc.cmp_eq_lt.symm
    · exact same z old
  obtain ⟨e,efix,eto⟩ := move_one (insert b E) a (f a) newcut
  obtain ⟨u,hu,agree⟩ := lift_or_turn b ba.ne g (f a) (cover a) e
    (fun z hz => efix z (Finset.mem_insert_of_mem hz)) (efix b (Finset.mem_insert_self ..)) eto out
  have uE := fix_mono (Finset.subset_insert ..) hu
  have resid : u⁻¹*g ∈ Fix (insert a E) := by
    intro z hz w
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [mul_smul,← agree w,inv_smul_smul]
    · exact (Fix E).mul_mem ((Fix E).inv_mem uE) hg z hz w
  have result := N.mul_mem (kFix hu) (kernel resid)
  simpa using result

theorem kernel_full (E D : Finset ℚ) (N : Subgroup group) (normal : NormalOver N E)
    (h : Fix (E ∪ D) ≤ N) : Fix E ≤ N := by
  induction D using Finset.induction_on with
  | empty => simpa using h
  | insert a D _ ih =>
    apply ih
    apply drop_pair (a := a) (fun k hk => normal k (fix_mono Finset.subset_union_left hk))
    simpa [Finset.union_insert] using h

end PincusX
end

section
namespace PincusX
open Set
open scoped Pointwise Classical
variable {A : Type*} [MulAction group A]

/-- The order on S and its domain are both fixed by one support of
rational pairs. The relation itself is a genuine well-order. -/
def wellOrderable (S : Set A) : Prop :=
  ∃ (E : Finset ℚ) (r : S → S → Prop), IsWellOrder S r ∧
    ∀ g ∈ Fix E, ∃ e : r ≃r r, ∀ x : S, (e x).val = g • x.val

def pointwise (S : Set A) : Subgroup group where
  carrier := {g | ∀ x ∈ S, g • x = x}
  one_mem' := fun x _ => one_smul _ x
  mul_mem' := fun {g h} hg hh x hx => by rw [mul_smul,hh x hx,hg x hx]
  inv_mem' := fun {g} hg x hx => by rw [inv_smul_eq_iff,hg x hx]

theorem wellOrderable_iff (S : Set A) : wellOrderable S ↔ ∃ E : Finset ℚ, Fix E ≤ pointwise S := by
  constructor
  · rintro ⟨E,r,well,fix⟩
    letI : IsWellOrder S r := well
    refine ⟨E,fun g hg x hx => ?_⟩
    obtain ⟨e,he⟩ := fix g hg
    let y : S := ⟨x,hx⟩
    exact (he y).symm.trans (congrArg Subtype.val ((InitialSeg.refl r).eq_relIso e y))
  · rintro ⟨E,fix⟩
    exact ⟨E,WellOrderingRel,inferInstance,fun g hg => ⟨RelIso.refl _,fun x => (fix hg _ x.property).symm⟩⟩

theorem pointwise_normal {S : Set A} {E : Finset ℚ} (stable : ∀ k ∈ Fix E, k • S = S) :
    NormalOver (pointwise S) E := by
  intro k hk g hg x hx
  have back : k⁻¹ • x ∈ S := stable k⁻¹ ((Fix E).inv_mem hk) ▸ smul_mem_smul_set hx
  rw [mul_smul,mul_smul,hg _ back,smul_inv_smul]

theorem uniform {S : Set A} {E : Finset ℚ} (stable : ∀ k ∈ Fix E, k • S = S)
    (well : wellOrderable S) : Fix E ≤ pointwise S := by
  obtain ⟨D,fix⟩ := (wellOrderable_iff _).mp well
  exact kernel_full E D _ (pointwise_normal stable) ((fix_mono Finset.subset_union_right).trans fix)

/-- Banerjee–Gopaulsingh Question 6.7. A well-orderable family of
well-orderable sets has a well-orderable union in the named model. -/
theorem well_orderable_union (W : Set (Set A)) (family : wellOrderable W)
    (members : ∀ S ∈ W, wellOrderable S) : wellOrderable (⋃₀ W) := by
  obtain ⟨E,fix⟩ := (wellOrderable_iff _).mp family
  apply (wellOrderable_iff _).mpr
  refine ⟨E,fun g hg x hx => ?_⟩
  obtain ⟨S,hs,hx⟩ := Set.mem_sUnion.mp hx
  exact uniform (fun k hk => fix hk S hs) (members S hs) hg x hx

theorem finite_well_orderable (S : Set A) (h : S.Finite)
    (supported : ∀ x ∈ S, ∃ E : Finset ℚ, ∀ g ∈ Fix E, g • x = x) : wellOrderable S := by
  apply (wellOrderable_iff _).mpr
  induction S,h using Set.Finite.induction_on with
  | empty => exact ⟨∅,fun _ _ _ hx => hx.elim⟩
  | @insert x T _ _ ih =>
    obtain ⟨D,hd⟩ := supported x (Set.mem_insert _ _)
    obtain ⟨E,he⟩ := ih (fun z hz => supported z (Set.mem_insert_of_mem _ hz))
    refine ⟨D ∪ E,fun g hg z hz => ?_⟩
    rcases Set.mem_insert_iff.mp hz with rfl | mem
    · exact hd g (fix_mono Finset.subset_union_left hg)
    · exact he (fix_mono Finset.subset_union_right hg) z mem

/-- The domain family is pointwise fixed by this support, and so is the
chosen point in each member. This is a supported graph of a selector. -/
theorem finite_family_choice (W : Set (Set A)) (family : wellOrderable W)
    (finiteW : ∀ S ∈ W, S.Finite) (ne : ∀ S ∈ W, S.Nonempty)
    (objects : ∀ x ∈ ⋃₀ W, ∃ E : Finset ℚ, ∀ g ∈ Fix E, g • x = x) :
    ∃ (f : W → A) (E : Finset ℚ), (∀ S, f S ∈ S.val) ∧
      ∀ g ∈ Fix E, ∀ S : W, g • S.val = S.val ∧ g • f S = f S := by
  classical
  obtain ⟨D,fix⟩ := (wellOrderable_iff _).mp family
  have members (S : Set A) (hs : S ∈ W) := finite_well_orderable S (finiteW S hs)
    (fun x hx => objects x (Set.mem_sUnion.mpr ⟨S,hs,hx⟩))
  let f (S : W) := (ne S.val S.property).choose
  have mem (S : W) : f S ∈ S.val := (ne S.val S.property).choose_spec
  obtain ⟨E,all⟩ := (wellOrderable_iff _).mp (well_orderable_union W family members)
  refine ⟨f,D ∪ E,mem,?_⟩
  exact fun g hg S => ⟨fix (fix_mono Finset.subset_union_left hg) S S.property,
    all (fix_mono Finset.subset_union_right hg) _ (Set.mem_sUnion.mpr ⟨S.val,S.property,mem S⟩)⟩

end PincusX
end

end PincusFiniteChoice
