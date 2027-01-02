import DMM.Divisors
import DMM.Leading
import DMM.Correspondence
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


/-! A translation-period test for the DMM obstruction. This uses just two
16-point sections of C. No Gauss-map, area or branch-value input is needed.
All arguments about point sets work over any additive abelian group. -/
namespace DMM
open Function Set
variable {E : Type*} [AddCommGroup E]

def periods {G : Type*} [AddCommGroup G] (C : Set G) : Set G :=
  {z | ∀ p, p ∈ C ↔ p + z ∈ C}

lemma period_zero {G : Type*} [AddCommGroup G] (C : Set G) : (0:G) ∈ periods C :=
  fun p => by simp

lemma period_killed {S : Set E} (hs : S.ncard = 16) {v : E} (hv : v ∈ periods S) :
    (16:ℕ) • v = 0 := by
  have hfin : S.Finite := finite_of_ncard_ne_zero (by omega)
  let s := hfin.toFinset
  have mem (z : E) : z ∈ s ↔ z ∈ S := hfin.mem_toFinset
  have h : (∑ x ∈ s, (x + v)) = ∑ x ∈ s, x := by
    refine Finset.sum_bij (fun x _ => x + v) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun x hx => (mem _).mpr ((hv x).mp ((mem _).mp hx))
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro y hy
      refine ⟨y-v,(mem _).mpr ((hv _).mpr ?_),sub_add_cancel _ _⟩
      rw [sub_add_cancel]
      exact (mem _).mp hy
  have card : s.card = 16 := (ncard_eq_toFinset_card S hfin).symm.trans hs
  rw [Finset.sum_add_distrib,Finset.sum_const,card] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

def Sections16 (C : Set (E × E)) : Prop :=
  (∃ y, {x | (x,y) ∈ C}.ncard = 16) ∧ (∃ x, {y | (x,y) ∈ C}.ncard = 16)

lemma kill_horizontal {C : Set (E × E)} (s : Sections16 C)
    {v : E} (h : (v,0) ∈ periods C) : (16:ℕ) • v = 0 := by
  obtain ⟨y,hy⟩ := s.1
  apply period_killed hy
  intro x
  change (x,y) ∈ C ↔ (x+v,y) ∈ C
  simpa only [Prod.mk_add_mk,add_zero] using h (x,y)

lemma kill_vertical {C : Set (E × E)} (s : Sections16 C)
    {v : E} (h : (0,v) ∈ periods C) : (16:ℕ) • v = 0 := by
  obtain ⟨x,hx⟩ := s.2
  apply period_killed hx
  intro y
  change (x,y) ∈ C ↔ (x,y+v) ∈ C
  simpa only [Prod.mk_add_mk,add_zero] using h (x,y)

lemma horizontal_period_card {C : Set (E × E)} (s : Sections16 C) :
    0 < {v : E | (v,0) ∈ periods C}.ncard := by
  obtain ⟨y,hy⟩ := s.1
  have hf : {x | (x,y) ∈ C}.Finite := finite_of_ncard_ne_zero (by omega)
  obtain ⟨x,hx⟩ := (ncard_pos hf).mp (by omega)
  have fi := hf.preimage (f := fun v => x + v) (fun _ _ _ _ he => add_left_cancel he)
  have sub : {v : E | (v,0) ∈ periods C} ⊆ (fun v => x + v) ⁻¹' {x | (x,y) ∈ C} := by
    intro v hv
    change (v,0) ∈ periods C at hv
    change (x+v,y) ∈ C
    simpa only [Prod.mk_add_mk,add_zero] using (hv (x,y)).mp hx
  exact (ncard_pos (fi.subset sub)).mpr ⟨0,period_zero C⟩

/-- Cardinality of a complete pullback under a surjective additive map.
The equality also holds for infinite sets with the ncard convention. -/
lemma pull_ncard (f : E →+ E) (sur : Surjective f) (S : Set E) :
    (f ⁻¹' S).ncard = S.ncard * {x | f x = 0}.ncard := by
  choose g hg using sur
  rw [← ncard_prod]
  symm
  refine ncard_congr (fun p _ => g p.1 + p.2) ?_ ?_ ?_
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change f y = 0 at hy
    change f (g x + y) ∈ S
    rwa [map_add,hg,hy,add_zero]
  · rintro ⟨x,y⟩ ⟨u,v⟩ ⟨_,hy⟩ ⟨_,hv⟩ eq
    change g x + y = g u + v at eq
    change f y = 0 at hy
    change f v = 0 at hv
    have h := congrArg f eq
    rw [map_add,map_add,hg,hg,hy,hv,add_zero,add_zero] at h
    subst u
    exact Prod.ext rfl (add_left_cancel eq)
  · intro z hz
    refine ⟨(f z,z-g (f z)),⟨hz,?_⟩,?_⟩
    · change f (z - g (f z)) = 0
      rw [map_sub,hg,sub_self]
    · exact add_sub_cancel _ _

lemma pull_period {G : Type*} [AddCommGroup G] (f : G →+ G) (sur : Surjective f)
    (a : G) (C : Set G) (z : G) :
    z ∈ periods ((fun w => f w + a) ⁻¹' C) ↔ f z ∈ periods C := by
  constructor
  · intro h p
    obtain ⟨x,hx⟩ := sur (p-a)
    have eq := h x
    change f x + a ∈ C ↔ f (x+z) + a ∈ C at eq
    rw [map_add,add_right_comm,hx,sub_add_cancel] at eq
    exact eq
  · intro h x
    change f x + a ∈ C ↔ f (x+z) + a ∈ C
    rw [map_add,add_right_comm]
    exact h _

/-- The eigenspace calculation only needs one nonzero point in the
kernel of the first CM map. Here J is multiplication by i. -/
lemma cm_kernel_point (J α β : E →+ E)
    (j2 : ∀ x, J (J x) = -x)
    (ha : ∀ x, α x = x + x + J x) (hb : ∀ x, β x = x + x - J x)
    (e : ∃ z, z ≠ 0 ∧ α z = 0) :
    ∃ z, z ≠ 0 ∧ α z = 0 ∧ β z = -z ∧ (16:ℕ) • z = z := by
  obtain ⟨z,hz,h⟩ := e
  have je : J z = -(z + z) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← ha,h]
  have jz := j2 z
  rw [je,map_neg,map_add,je] at jz
  have four : (4:ℕ) • z = -z := by
    rw [← jz]
    abel
  refine ⟨z,hz,h,?_,?_⟩
  · rw [hb,je,← four]
    abel
  · rw [show 16 = 4 * 4 by decide,mul_nsmul,four,smul_neg,four,neg_neg]

def torus (α β : E →+ E) := α.prodMap β

lemma torus_surj {α β : E →+ E} (a : Surjective α) (b : Surjective β) :
    Surjective (torus α β) := by
  rintro ⟨x,y⟩
  obtain ⟨p,hp⟩ := a x
  obtain ⟨q,hq⟩ := b y
  exact ⟨(p,q), Prod.ext hp hq⟩

lemma torus_iterate (α β : E →+ E) (x y : E) (j : ℕ) :
    (torus α β)^[j] (x,y) = (α^[j] x,β^[j] y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply' α,iterate_succ_apply' β]
    rfl

structure ScalarCover (α β : E →+ E) where
  lin : E →+ E
  onto : Surjective lin
  comm₁ : Function.Commute lin α
  comm₂ : Function.Commute lin β
  shift : E × E

variable {α β : E →+ E}

def coverMap (u : ScalarCover α β) (x : E × E) := torus u.lin u.lin x + u.shift

lemma cover_surj (u : ScalarCover α β) : Surjective (coverMap u) := by
  intro p
  obtain ⟨x,hx⟩ := torus_surj u.onto u.onto (p-u.shift)
  exact ⟨x,by rw [coverMap,hx,sub_add_cancel]⟩

def sheets (u : ScalarCover α β) (C : Set (E × E)) (j : ℕ) :=
  coverMap u ⁻¹' ((torus α β)^[j] ⁻¹' C)

lemma sheet_period (u : ScalarCover α β) (C : Set (E × E))
    (a : Surjective α) (b : Surjective β) (j : ℕ) (x y : E) :
    (x,y) ∈ periods (sheets u C j) ↔ (u.lin (α^[j] x),u.lin (β^[j] y)) ∈ periods C := by
  have push (j : ℕ) (z : E × E) :
      z ∈ periods ((torus α β)^[j] ⁻¹' C) ↔ (torus α β)^[j] z ∈ periods C := by
    induction j generalizing z with
    | zero => exact Iff.rfl
    | succ j ih =>
      rw [iterate_succ,preimage_comp]
      have h := pull_period (torus α β) (torus_surj a b) 0 ((torus α β)^[j] ⁻¹' C) z
      simp only [add_zero] at h
      exact h.trans (ih _)
  unfold sheets coverMap
  rw [pull_period _ (torus_surj u.onto u.onto),push]
  change (torus α β)^[j] (u.lin x,u.lin y) ∈ periods C ↔ _
  rw [torus_iterate,u.comm₁.iterate_right j x,u.comm₂.iterate_right j y]

lemma iterate_zero (f : E →+ E) (n : ℕ) : f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,map_zero]

lemma period_both {u v : ScalarCover α β} {C : Set (E × E)}
    (a : Surjective α) (b : Surjective β) {j d : ℕ}
    (eq : sheets u C j = sheets v C (d+j)) (x y : E) :
    (u.lin x,u.lin y) ∈ periods C ↔
    (v.lin (α^[d] x),v.lin (β^[d] y)) ∈ periods C := by
  obtain ⟨X,hX⟩ := a.iterate j x
  obtain ⟨Y,hY⟩ := b.iterate j y
  have h := (sheet_period u C a b j X Y).symm
  rw [eq,sheet_period v C a b,iterate_add_apply,iterate_add_apply,hX,hY] at h
  exact h

/-- Pullbacks at different times cannot be equal. The two scalar maps
can have arbitrary common isogeny factors. No bound on their degrees is
needed. -/
theorem time_separation (u v : ScalarCover α β) {C : Set (E × E)}
    (s : Sections16 C) (a : Surjective α) (b : Surjective β)
    (e : ∃ z, z ≠ 0 ∧ α z = 0 ∧ β z = -z ∧ (16:ℕ) • z = z)
    {j k : ℕ} (lt : j < k) : sheets u C j ≠ sheets v C k := by
  obtain ⟨z,hz,ha,hb,h16⟩ := e
  obtain ⟨x,hx⟩ := v.onto z
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
  rw [show k = (d+1)+j by omega]
  intro eq
  have h1 := period_both a b eq x 0
  rw [iterate_zero, map_zero,map_zero,v.comm₁.iterate_right _ _,hx,
      iterate_succ_apply,ha,iterate_zero] at h1
  have kill := kill_horizontal s (h1.mpr (period_zero C))
  have h2 := period_both a b eq 0 ((16:ℕ) • x)
  rw [iterate_zero,map_zero,map_zero,map_nsmul,kill,v.comm₂.iterate_right _ _,
    map_nsmul,hx,h16] at h2
  have e' := kill_vertical s (h2.mp (period_zero C))
  have alt (n : ℕ) : β^[n] z = z ∨ β^[n] z = -z := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      rcases ih with h|h
      · right; rw [h,hb]
      · left
        rw [h,map_neg,hb,neg_neg]
  rcases alt (d+1) with h|h
  · exact hz (h16.symm.trans ((congrArg (fun p => (16:ℕ) • p) h).symm.trans e'))
  · rw [h,smul_neg,h16,neg_eq_zero] at e'
    exact hz e'

noncomputable def linDegree (u : ScalarCover α β) := {x | u.lin x = 0}.ncard

/-- On the same time slice, equality would give equality of degrees
by counting full preimages of the finite horizontal period group. -/
theorem cover_separation {u v : ScalarCover α β} {C : Set (E × E)}
    (s : Sections16 C) (a : Surjective α) (b : Surjective β)
    (ne : linDegree u ≠ linDegree v)
    (j : ℕ) : sheets u C j ≠ sheets v C j := by
  intro h
  let S := {x : E | (x,0) ∈ periods C}
  have e : u.lin ⁻¹' S = v.lin ⁻¹' S := by
    ext x
    have h1 := period_both (d := 0) a b (show sheets u C j = sheets v C (0+j) by simpa) x 0
    rw [map_zero,iterate_zero,map_zero,iterate_zero_apply] at h1
    exact h1
  have car := congrArg Set.ncard e
  rw [pull_ncard _ u.onto,pull_ncard _ v.onto] at car
  exact ne (Nat.eq_of_mul_eq_mul_left (horizontal_period_card s) car)

/-- A list of curve point sets. A formal application would take all
irreducible curves on the torus. -/
structure CurveList (G : Type*) where
  carrier : Set (Set G)
  infinite : ∀ p ∈ carrier, p.Infinite
  meet : ∀ p ∈ carrier, ∀ q ∈ carrier, p ≠ q → (p ∩ q).Finite

lemma singleton_cover {G : Type*} {curves : CurveList G} {p q : Set G}
    (hp : p ∈ curves.carrier) (hq : q ∈ curves.carrier) (h : p ⊆ q) : p = q := by
  by_contra he
  exact curves.infinite p hp ((curves.meet p hp q hq he).subset (fun _ hx => ⟨hx,h hx⟩))

lemma torus_fixed_shift (u : ScalarCover α β) {j : ℕ} (x : E × E)
    (h : (torus α β)^[j] u.shift = u.shift) :
    (torus α β)^[j] (coverMap u x) = coverMap u ((torus α β)^[j] x) := by
  have add (n : ℕ) (p q : E × E) : (torus α β)^[n] (p+q) =
      (torus α β)^[n] p + (torus α β)^[n] q := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',ih,map_add,iterate_succ_apply' _ n p,iterate_succ_apply' _ n q]
  obtain ⟨p,q⟩ := x
  rw [coverMap,coverMap,add,h,torus_iterate,torus_iterate]
  change (α^[j] (u.lin p),β^[j] (u.lin q)) + u.shift = (u.lin (α^[j] p),u.lin (β^[j] q)) + u.shift
  rw [u.comm₁.iterate_right j p,u.comm₂.iterate_right j q]

lemma sheet_return {u : ScalarCover α β} {m : ℕ}
    (h : (torus α β)^[m] u.shift = u.shift)
    (C : Set (E × E)) (j n : ℕ) :
    ((torus α β)^[m])^[n] ⁻¹' sheets u C j = sheets u C (j+m*n) := by
  ext x
  rw [← iterate_mul]
  change (torus α β)^[j] (coverMap u ((torus α β)^[m*n] x)) ∈ C ↔
    (torus α β)^[j+m*n] (coverMap u x) ∈ C
  have he : (torus α β)^[m*n] u.shift = u.shift := by
    rw [iterate_mul,iterate_fixed h]
  rw [← torus_fixed_shift _ _ he,iterate_add_apply]

/-- A repeat of the forward image of C puts C in finitely many
translates of a higher pullback. One of those would have to equal C. -/
lemma image_escape {C : Set (E × E)} (s : Sections16 C)
    (a : Surjective α) (b : Surjective β)
    (e : ∃ z, z ≠ 0 ∧ α z = 0 ∧ β z = -z ∧ (16:ℕ) • z = z)
    (finite : ∀ i : ℕ, {x | (torus α β)^[i] x = 0}.Finite)
    (curves : CurveList (E × E))
    (h : C ∈ curves.carrier)
    (sets : ∀ (n : ℕ) (p : E × E), (fun x => (torus α β)^[n] x + p) ⁻¹' C ∈ curves.carrier)
    {i k : ℕ} (lt : i < k) : (torus α β)^[i] '' C ≠ (torus α β)^[k] '' C := by
  let A := torus α β
  let d := k-i
  have hd : 0 < d := by dsimp [d]; omega
  intro he
  have avoid (p : E × E) : C ≠ (fun x => A^[d] x + p) ⁻¹' C := by
    let idc (c : E × E) : ScalarCover α β :=
      ⟨AddMonoidHom.id E,fun x => ⟨x,rfl⟩,fun _ => rfl,fun _ => rfl,c⟩
    obtain ⟨q,hq⟩ := (torus_surj a b).iterate d p
    have id₁ : sheets (idc 0) C 0 = C := by
      ext x
      change x + 0 ∈ C ↔ x ∈ C
      rw [add_zero]
    have id₂ : sheets (idc q) C d = (fun x => A^[d] x + p) ⁻¹' C := by
      ext x
      change A^[d] (x+q) ∈ C ↔ A^[d] x + p ∈ C
      have add (n : ℕ) : A^[n] (x+q) = A^[n] x + A^[n] q := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [iterate_succ_apply',ih,map_add,iterate_succ_apply' _ n x,iterate_succ_apply' _ n q]
      rw [add,show A^[d] q = p from hq]
    exact fun h => time_separation (idc 0) (idc q) s a b e hd (id₁.trans (h.trans id₂.symm))
  have f := (finite i).biUnion
    (t := fun p => C ∩ ((fun x => A^[d] x + p) ⁻¹' C))
    (fun p _ => curves.meet C h _ (sets d p) (avoid p))
  apply curves.infinite C h
  apply f.subset
  intro x hx
  obtain ⟨y,hy,eq⟩ := he.symm.subset (Set.mem_image_of_mem _ hx)
  have e₁ : A^[i] y = A^[i] (A^[d] x) := by
    rw [← iterate_add_apply, show i+d=k by dsimp [d]; omega]
    exact eq
  have sub (n : ℕ) : A^[n] (y-A^[d] x) = A^[n] y - A^[n] (A^[d] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',ih,map_sub,iterate_succ_apply' _ n y,iterate_succ_apply' _ n (A^[d] x)]
  refine mem_iUnion₂.mpr ⟨y-A^[d] x,?_,hx,?_⟩
  · change A^[i] (y-A^[d] x) = 0
    rw [sub,e₁,sub_self]
  · change A^[d] x + (y-A^[d] x) ∈ C
    rwa [add_sub_cancel]

/-- A one-return form of the support argument. The desired contradiction
uses just one comparison of homogeneous polynomials. The coefficients
of the two lists need only be known on prime curves in the backward
and forward orbit of the first term. -/
lemma single_return {P : Type*} (T : P → P) (p : ℕ → P)
    (D U V : P → ℤ) (finite : {x | D x ≠ 0}.Finite)
    (inj : Injective p)
    (back : ∀ n, T (p (n+1)) = p n)
    (outside : ∀ n, U (p (n+1)) = 0)
    (moving : Injective (fun n : ℕ => T^[n] (p 0)))
    (negative : ∀ n, V (p n) = 0)
    (off : ∀ n, V (T^[n] (p 0)) = 0)
    (effective : ∀ x, 0 ≤ U x)
    (pos : 0 < U (p 0))
    (balance : ∀ x, U x - V x = D x - D (T x)) : False := by
  have same (n : ℕ) : D (p n) = D (p 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := balance (p (n+1))
      rw [back,outside,negative,ih] at h
      omega
  have zero : D (p 0) = 0 := by
    by_contra h
    exact Set.infinite_range_of_injective inj (finite.subset (by
      rintro _ ⟨n,rfl⟩
      exact fun he => h ((same n).symm.trans he)))
  have drop (n : ℕ) : D (T^[n+1] (p 0)) < 0 := by
    induction n with
    | zero =>
      have eq := balance (T^[0] (p 0))
      rw [off,← iterate_succ_apply' T 0,iterate_zero_apply,zero] at eq
      rw [sub_zero] at eq
      exact sub_pos.mp (eq ▸ pos : (0:ℤ) < 0 - D (T^[Nat.succ 0] (p 0)))
    | succ n ih =>
      have eq := balance (T^[n+1] (p 0))
      rw [off,← iterate_succ_apply' T (n+1)] at eq
      have h := effective (T^[n+1] (p 0))
      rw [sub_zero] at eq
      exact lt_of_le_of_lt (sub_nonneg.mp (eq ▸ h : (0:ℤ) ≤ D (T^[n+1] (p 0)) - D (T^[Nat.succ (n+1)] (p 0)))) ih
  apply Set.infinite_range_of_injective (f := fun n => T^[n+1] (p 0))
    (fun _ _ h => Nat.succ.inj (moving h))
  apply finite.subset
  rintro _ ⟨n,rfl⟩
  exact (drop n).ne

/-- Inputs about the ambient torus and the curve classes, without a
Gauss map. Geometrically the translates and pullbacks below are smooth
ample curves and hence irreducible. -/
structure AxisModel (u v : ScalarCover α β) (C : Set (E × E)) (m : ℕ) where
  sections : Sections16 C
  first : Surjective α
  second : Surjective β
  imaginary : E →+ E
  square : ∀ x, imaginary (imaginary x) = -x
  plus : ∀ x, α x = x + x + imaginary x
  minus : ∀ x, β x = x + x - imaginary x
  point : ∃ z, z ≠ 0 ∧ α z = 0
  degrees : linDegree u ≠ linDegree v
  finite : ∀ n : ℕ, {x | (torus α β)^[n] x = 0}.Finite
  positive : 0 < m
  ufix : (torus α β)^[m] u.shift = u.shift
  vfix : (torus α β)^[m] v.shift = v.shift
  curves : CurveList (E × E)
  base : C ∈ curves.carrier
  translated : ∀ (n : ℕ) (p : E × E),
    (fun x => (torus α β)^[n] x + p) ⁻¹' C ∈ curves.carrier
  pullU : ∀ j, sheets u C j ∈ curves.carrier
  pullV : ∀ j, sheets v C j ∈ curves.carrier
  direct : ∀ p ∈ curves.carrier, ((torus α β)^[m] '' p) ∈ curves.carrier

variable {u v : ScalarCover α β} {m : ℕ} {C : Set (E × E)}

def pushCurve (g : AxisModel u v C m) (p : g.curves.carrier) : g.curves.carrier :=
  ⟨_,g.direct _ p.property⟩

def curveAt (g : AxisModel u v C m) (j : ℕ) : g.curves.carrier :=
  ⟨sheets u C j,g.pullU j⟩

lemma push_apply (g : AxisModel u v C m) (p : g.curves.carrier) (n : ℕ) :
    ((pushCurve g)^[n] p).val = ((torus α β)^[m])^[n] '' p.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (torus α β)^[m] '' ((pushCurve g)^[n] p).val = _
    rw [ih,image_image,iterate_succ']
    rfl

lemma first_orbit (g : AxisModel u v C m) (n : ℕ) :
    coverMap u '' ((pushCurve g)^[n] (curveAt g 0)).val = (torus α β)^[m*n] '' C := by
  rw [push_apply,← iterate_mul,image_image]
  have eq : (coverMap u ∘ (torus α β)^[m*n]) = (torus α β)^[m*n] ∘ coverMap u := by
    ext1 x
    exact (torus_fixed_shift u x (by rw [iterate_mul,iterate_fixed g.ufix])).symm
  simp only [Function.comp_def] at eq
  rw [eq,← image_image]
  change (torus α β)^[m*n] '' (coverMap u '' (coverMap u ⁻¹' C)) = _
  rw [image_preimage_eq _ (cover_surj u)]

lemma orbit_inj (g : AxisModel u v C m) :
    Injective (fun n : ℕ => (pushCurve g)^[n] (curveAt g 0)) := by
  intro i k h
  have eq := congrArg (fun p : g.curves.carrier => coverMap u '' p.val) h
  change coverMap u '' ((pushCurve g)^[i] (curveAt g 0)).val =
    coverMap u '' ((pushCurve g)^[k] (curveAt g 0)).val at eq
  rw [first_orbit,first_orbit] at eq
  have e := cm_kernel_point g.imaginary α β g.square g.plus g.minus g.point
  have sep := fun {i k : ℕ} (lt : i < k) => image_escape g.sections g.first g.second e
    g.finite g.curves g.base g.translated (Nat.mul_lt_mul_of_pos_left lt g.positive)
  rcases lt_trichotomy i k with lt|he|gt
  · exact (sep lt eq).elim
  · exact he
  · exact (sep gt eq.symm).elim

lemma left_right_ne (g : AxisModel u v C m) (i k : ℕ) : sheets u C i ≠ sheets v C k := by
  have e := cm_kernel_point g.imaginary α β g.square g.plus g.minus g.point
  rcases lt_trichotomy i k with lt|eq|gt
  · exact time_separation _ _ g.sections g.first g.second e lt
  · subst k
    exact cover_separation g.sections g.first g.second g.degrees _
  · exact (time_separation _ _ g.sections g.first g.second e gt).symm

lemma backprime (g : AxisModel u v C m) (n : ℕ) :
    pushCurve g (curveAt g (m*(n+1))) = curveAt g (m*n) := by
  apply Subtype.ext
  change (torus α β)^[m] '' sheets u C (m*(n+1)) = sheets u C (m*n)
  have eq := sheet_return g.ufix C (m*n) 1
  simp only [iterate_one,mul_one] at eq
  rw [Nat.mul_succ,← eq,image_preimage_eq _ ((torus_surj g.first g.second).iterate m)]

/-- For an effective divisor supported on the first m sheets, zero
coefficients correspond precisely to primes lying in none of them. -/
def onSheets (g : AxisModel u v C m) (w : ScalarCover α β)
    (U : g.curves.carrier → ℤ) :=
  (∀ p, 0 ≤ U p) ∧ (∀ p, 0 < U p ↔ ∃ i < m, p.val ⊆ sheets w C i)

/-- From just one return-time identity, deduce the contradiction. -/
theorem axis_obstruction (g : AxisModel u v C m) (D U V : g.curves.carrier → ℤ)
    (hf : {p | D p ≠ 0}.Finite) (hu : onSheets g u U) (hv : onSheets g v V)
    (balance : ∀ p, U p - V p = D p - D (pushCurve g p)) : False := by
  have e := cm_kernel_point g.imaginary α β g.square g.plus g.minus g.point
  have hs : Injective (sheets u C) := by
    intro i k he
    rcases lt_trichotomy i k with lt|eq|gt
    · exact (time_separation _ _ g.sections g.first g.second e lt he).elim
    · exact eq
    · exact (time_separation _ _ g.sections g.first g.second e gt he.symm).elim
  apply single_return (pushCurve g) (fun n => curveAt g (m*n)) D U V hf _ (backprime g)
    _ _ _ _ hu.1 _ balance
  · intro i k eq
    exact Nat.eq_of_mul_eq_mul_left g.positive (hs (congrArg Subtype.val eq))
  · intro n
    by_contra ne
    obtain ⟨i,hi,sub⟩ := (hu.2 _).mp ((hu.1 _).lt_of_ne (Ne.symm ne))
    have eq := hs (singleton_cover (curves := g.curves) (g.pullU _) (g.pullU i) sub)
    rw [Nat.mul_succ] at eq
    omega
  · rw [Nat.mul_zero]
    exact orbit_inj g
  · intro n
    by_contra ne
    obtain ⟨i,_,sub⟩ := (hv.2 _).mp ((hv.1 _).lt_of_ne (Ne.symm ne))
    exact left_right_ne g _ i
      (singleton_cover (curves := g.curves) (g.pullU _) (g.pullV i) sub)
  · intro n
    rw [Nat.mul_zero]
    by_contra ne
    obtain ⟨i,_,sub⟩ := (hv.2 _).mp ((hv.1 _).lt_of_ne (Ne.symm ne))
    rw [push_apply] at sub
    have incl : sheets u C 0 ⊆ sheets v C (i+m*n) := by
      rw [← sheet_return g.vfix]
      exact image_subset_iff.mp sub
    exact left_right_ne g _ _ (singleton_cover (curves := g.curves) (g.pullU _) (g.pullV _) incl)
  · rw [Nat.mul_zero]
    exact (hu.2 _).mpr ⟨0,g.positive,Subset.rfl⟩

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

/-- The two laws used on a single return:
orders of pullbacks of the normal section detect containment of a
prime curve, and orders of the residual section are transported by
the étale map. All objects concern the original prime curves. -/
structure PullbackOrders (g : AxisModel u v C m) (w : ScalarCover α β)
    (b : ℕ → S) (h h' c : S) where
  ord : g.curves.carrier → SectionOrder S
  nonneg : ∀ p i, i < m → 0 ≤ (ord p).val (b i)
  zeros : ∀ p i, i < m → (0 < (ord p).val (b i) ↔
    ∀ x ∈ p.val, (torus α β)^[i] (coverMap w x) ∈ C)
  finite : {p | (ord p).val h ≠ 0}.Finite
  transport : ∀ p, (ord p).val h' = (ord (pushCurve g p)).val h
  constant : ∀ p, (ord p).val c = 0

omit [IsDomain S] in
lemma normal_support {g : AxisModel u v C m} {w : ScalarCover α β}
    {b : ℕ → S} {h h' c : S} (o : PullbackOrders g w b h h' c)
    {e : ℕ} (he : 0 < e) :
    onSheets g w (fun p => (e:ℤ) * ∑ i ∈ Finset.range m, (o.ord p).val (b i)) := by
  have he' : 0 < (e:ℤ) := by exact_mod_cast he
  have hpos (p : g.curves.carrier) (i : ℕ) (hi : i ∈ Finset.range m) :=
    o.nonneg p i (Finset.mem_range.mp hi)
  constructor
  · exact fun p => mul_nonneg he'.le (Finset.sum_nonneg (hpos p))
  · intro p
    constructor
    · intro pos
      by_contra! hn
      have zero (i : ℕ) (hi : i ∈ Finset.range m) : (o.ord p).val (b i) = 0 := by
        have hm := Finset.mem_range.mp hi
        apply le_antisymm _ (hpos p i hi)
        exact le_of_not_gt (fun hp => hn i hm ((o.zeros p i hm).mp hp))
      dsimp only at pos
      rw [Finset.sum_eq_zero zero,mul_zero] at pos
      exact (lt_irrefl _ pos)
    · rintro ⟨i,hi,sub⟩
      exact mul_pos he' (Finset.sum_pos' (hpos p)
        ⟨i,Finset.mem_range.mpr hi,(o.zeros p i hi).mpr sub⟩)

/-- No simultaneous commutation on a common target equation P.
F denotes substitution by the return iterate, G₁ and G₂ by the two
powers of the putative witness, and π restriction to the quadric.
The two scalar factors allow any choice of homogeneous lifts.
The last hypothesis is equality of the orders of the pullbacks of K,
as is the case when G₁ and G₂ induce equal maps along the two covers.
No vanishing order comparison (5.3) or (5.4) is assumed. -/
theorem no_commuting_lifts (g : AxisModel u v C m)
    (F G₁ G₂ : R →+* R) (π : R →+* S) (q P B K H₁ H₂ c₁ c₂ : R)
    {e₁ e₂ r : ℕ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hr : 0 < r)
    (hq : q ≠ 0) (hq' : π q = 0)
    (hf : F q = q * B) (hp : F P = P^r * K)
    (hg₁ : G₁ P = q^e₁ * H₁) (hg₂ : G₂ P = q^e₂ * H₂)
    (hh₁ : π (F H₁) ≠ 0) (hh₂ : π (F H₂) ≠ 0)
    (b : ℕ → S) (hB : π B = ∏ i ∈ Finset.range m, b i)
    (hb : ∀ i < m, b i ≠ 0)
    (left : PullbackOrders g u b (π H₁) (π (F H₁)) (π c₁))
    (right : PullbackOrders g v b (π H₂) (π (F H₂)) (π c₂))
    (same : ∀ p, (left.ord p).val (π (G₁ K)) = (right.ord p).val (π (G₂ K))) :
    ¬ (F (G₁ P) = c₁ * G₁ (F P) ∧ F (G₂ P) = c₂ * G₂ (F P)) := by
  rintro ⟨comm₁,comm₂⟩
  apply axis_obstruction g (fun p => (left.ord p).val (π H₁) - (right.ord p).val (π H₂))
    _ _ _ (normal_support left he₁) (normal_support right he₂)
  · intro p
    have h1 := (leading_order F G₁ π q P B K H₁ c₁ he₁ hr hq hq' hf hp hg₁
      comm₁ hh₁ (left.ord p) (left.constant p) b m hB hb).2
    have h2 := (leading_order F G₂ π q P B K H₂ c₂ he₂ hr hq hq' hf hp hg₂
      comm₂ hh₂ (right.ord p) (right.constant p) b m hB hb).2
    rw [left.transport,same] at h1
    rw [right.transport] at h2
    exact subtract_orders h1 h2
  · apply (left.finite.union right.finite).subset
    intro p hp'
    exact or_iff_not_imp_left.mpr (by
      intro h h'
      apply hp'
      exact sub_eq_zero.mpr ((not_not.mp h).trans h'.symm))

end DMM
