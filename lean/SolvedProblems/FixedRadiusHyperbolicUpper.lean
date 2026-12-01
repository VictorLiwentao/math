module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

namespace QuotientBallTraces
open Real UpperHalfPlane Set
open scoped UpperHalfPlane

def recenter (a z : ℍ) : ℍ := (⟨a.im⁻¹,inv_pos.mpr a.im_pos⟩ : {x:ℝ//0<x}) • ((-a.re)+ᵥz)
theorem recenter_iso (a : ℍ) : Isometry (recenter a) := (UpperHalfPlane.isometry_pos_mul _).comp (UpperHalfPlane.isometry_real_vadd _)
theorem recenter_self (a : ℍ) : recenter a a=UpperHalfPlane.I := by
  apply UpperHalfPlane.ext_re_im <;> simp [recenter,UpperHalfPlane.I,a.im_pos.ne']

def boxScale (D : ℝ) := 2*exp D
theorem box_pos (D : ℝ) : 0<boxScale D := mul_pos (by norm_num) (exp_pos D)
theorem ball_box {z : ℍ} {D : ℝ} (D0 : 0≤D) (zd : dist UpperHalfPlane.I z≤D) :
    |z.re|≤boxScale D ∧ z.im≤boxScale D ∧ (boxScale D)⁻¹≤z.im := by
  let U := boxScale D
  have ep : cosh D≤exp D := by
    rw [cosh_eq]
    have := exp_le_exp.mpr (show -D≤D by linarith)
    linarith
  have le := (cosh_le_cosh.mpr (by simpa [abs_of_nonneg D0,abs_of_nonneg dist_nonneg] using zd : |dist UpperHalfPlane.I z|≤|D|)).trans ep
  rw [UpperHalfPlane.cosh_dist'] at le
  have dc : ((0-z.re)^2+1^2+z.im^2)/(2*1*z.im)≤exp D := le
  have q := (div_le_iff₀ (show 0<2*1*z.im by positivity)).mp dc
  have sum : z.re^2+1+z.im^2≤U*z.im := by dsimp [U,boxScale];linarith
  have Z : z.im≤U := by
    by_contra! no;nlinarith [mul_pos z.im_pos (sub_pos.mpr no),sq_nonneg z.re]
  have P := box_pos D
  have A := mul_le_mul_of_nonneg_left Z P.le
  refine ⟨(sq_le_sq₀ (abs_nonneg _) P.le).mp ?_,Z,?_⟩
  · rw [sq_abs];nlinarith [sq_nonneg z.im]
  · rw [inv_le_iff_one_le_mul₀ P];nlinarith [sq_nonneg z.re,sq_nonneg z.im]

def gridN (D δ : ℝ) := ⌊4*(boxScale D)^2/sinh (δ/2)⌋₊+1

theorem floor_gap {x y v U : ℝ} (vp : 0<v) (hx : -U≤x) (hy : -U≤y)
    (eq : ⌊(x+U)/v⌋₊=⌊(y+U)/v⌋₊) : |x-y|<v := by
  have A := Nat.floor_le (div_nonneg (by linarith : 0≤x+U) vp.le)
  have B := Nat.floor_le (div_nonneg (by linarith : 0≤y+U) vp.le)
  have C := Nat.lt_floor_add_one ((x+U)/v)
  have D := Nat.lt_floor_add_one ((y+U)/v)
  rw [eq] at A C
  obtain ⟨l,h⟩ : -1<(x+U)/v-(y+U)/v ∧ (x+U)/v-(y+U)/v<1 := by constructor <;> linarith
  rw [←sub_div] at l h
  have l' := (lt_div_iff₀ vp).mp l
  have h' := (div_lt_iff₀ vp).mp h
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Every separated family in an H² ball embeds in an explicit finite grid, uniformly
over the center of the ball. No local finiteness assumption on the indexing type is used. -/
theorem pack_injection {ι : Type*} (a : ℍ) (p : ι→ℍ) {D δ : ℝ} (D0 : 0≤D) (dp : 0<δ)
    (near : ∀ i,dist a (p i)≤D) (sep : ∀ i j,i≠j → δ≤dist (p i) (p j)) :
    ∃ f : ι→Fin (gridN D δ)×Fin (gridN D δ),Function.Injective f := by
  let U:=boxScale D
  let c:=sinh (δ/2)
  let v:=c/(2*U)
  have cp : 0<c:=sinh_pos_iff.mpr (by linarith)
  have up : 0<U:=box_pos D
  have vp : 0<v:=div_pos cp (by positivity)
  let z i:=recenter a (p i)
  have box (i : ι) := ball_box (z:=z i) D0 (by simpa only [z,←recenter_self a,(recenter_iso a).dist_eq] using near i)
  have eqv : 2*U/v = 4*U^2/c := by dsimp only [v];field_simp [cp.ne',up.ne'];ring
  let code (x : ℝ) (h : x≤U) : Fin (gridN D δ) := ⟨⌊(x+U)/v⌋₊,by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    rw [←eqv]
    exact div_le_div_of_nonneg_right (by linarith) vp.le⟩
  let f i := (code (z i).re ((le_abs_self _).trans (box i).1),code (z i).im (box i).2.1)
  refine ⟨f,?_⟩
  intro i j eq
  by_contra ne
  have r := floor_gap vp (abs_le.mp (box i).1).1 (abs_le.mp (box j).1).1 (congrArg (fun u=>u.1.val) eq)
  have t := floor_gap vp (by linarith [(z i).im_pos] : -U≤(z i).im) (by linarith [(z j).im_pos] : -U≤(z j).im) (congrArg (fun u=>u.2.val) eq)
  have eu : dist ((z i:ℍ):ℂ) (z j:ℂ)<2*v := by
    rw [dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by change |(z i).re-(z j).re|+|(z i).im-(z j).im|<2*v;linarith)
  have S := sep i j ne
  have S' : δ≤dist (z i) (z j) := by simpa only [z,(recenter_iso a).dist_eq] using S
  have sh := sinh_le_sinh.mpr (show δ/2≤dist (z i) (z j)/2 by linarith)
  rw [UpperHalfPlane.sinh_half_dist] at sh
  have hd := (le_div_iff₀ (show 0<2*sqrt ((z i).im*(z j).im) by positivity)).mp sh
  have ry : U⁻¹≤sqrt ((z i).im*(z j).im) := by
    apply Real.le_sqrt_of_sq_le
    simpa [pow_two] using mul_le_mul (box i).2.2 (box j).2.2 (inv_nonneg.mpr up.le) (z i).im_pos.le
  have l := mul_le_mul_of_nonneg_left ry (show 0≤2*c by positivity)
  have eq2 : 2*v=c*U⁻¹ := by dsimp [v];field_simp [up.ne']
  rw [eq2] at eu
  change c*(2*sqrt ((z i).im*(z j).im)) ≤ _ at hd
  nlinarith [mul_pos cp (inv_pos.mpr up)]

end QuotientBallTraces

namespace QuotientBallTraces
open Real Set UpperHalfPlane
open scoped UpperHalfPlane
variable (G : Type*) [Group G] [MulAction G ℍ]

/-- Deck transformations act by hyperbolic isometries, with a common lower displacement
bound for distinct translates at every point. -/
structure ThickAction (δ : ℝ) : Prop where
  positive : 0<δ
  iso (g : G) : Isometry fun z : ℍ=>g • z
  separate (a : ℍ) (g h : G) : g≠h → δ≤dist (g • a) (h • a)

def deckRel : Setoid ℍ where
  r x y := ∃ g : G,g • x=y
  iseqv := ⟨fun x=>⟨1,one_smul _ _⟩,by rintro x y ⟨g,rfl⟩;exact ⟨g⁻¹,inv_smul_smul g x⟩,by
    rintro x y z ⟨g,rfl⟩ ⟨h,rfl⟩;exact ⟨h*g,mul_smul _ _ _⟩⟩
abbrev DeckQuotient := Quotient (deckRel G)
def projectDeck (z : ℍ) : DeckQuotient G := Quotient.mk _ z
def orbitD (z w : ℍ) := sInf (Set.range fun g : G=>dist (g • z) w)
def quotientD (x y : DeckQuotient G) := orbitD G x.out y.out
def candidates (a : ℍ) (D : ℝ) := {g : G | dist a (g • a)≤D}

variable {G}
theorem candidates_embed {δ D : ℝ} (h : ThickAction G δ) (a : ℍ) (D0 : 0≤D) :
    ∃ f : candidates G a D→Fin (gridN D δ)×Fin (gridN D δ),Function.Injective f :=
  pack_injection a (fun g : candidates G a D=>g.val • a) D0 h.positive
    (fun g=>g.property) (fun i j ne=>h.separate a _ _ fun s=>ne (Subtype.ext s))

theorem candidates_finite {δ D : ℝ} (h : ThickAction G δ) (a : ℍ) (D0 : 0≤D) :
    Finite (candidates G a D) := by
  obtain ⟨f,inj⟩ := candidates_embed h a D0
  exact Finite.of_injective f inj

theorem candidates_card {δ D : ℝ} (h : ThickAction G δ) (a : ℍ) (D0 : 0≤D)
    [Fintype (candidates G a D)] : Fintype.card (candidates G a D)≤(gridN D δ)^2 := by
  obtain ⟨f,inj⟩ := candidates_embed h a D0
  simpa [pow_two] using Fintype.card_le_of_injective f inj

theorem deck_le (G : Type*) [Group G] [MulAction G ℍ] (x y : ℍ) (g : G) :
    orbitD G x y≤dist (g • x) y :=
  csInf_le ⟨0,by rintro _ ⟨i,rfl⟩;exact dist_nonneg⟩ ⟨g,rfl⟩

theorem deck_min {δ : ℝ} (h : ThickAction G δ) (x y : ℍ) :
    ∃ g : G,orbitD G x y=dist (g • x) y := by
  classical
  let A := candidates G x (2*dist x y)
  letI : Finite A := candidates_finite h x (by positivity)
  letI : Fintype A := Fintype.ofFinite _
  let one : A := ⟨1,by simp [A,candidates,dist_nonneg]⟩
  letI : Nonempty A := ⟨one⟩
  let f (g : A) := dist (g.val • x) y
  obtain ⟨i,_,min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨i,le_antisymm (deck_le _ _ _ _) (le_csInf (Set.range_nonempty _) ?_)⟩
  rintro _ ⟨g,rfl⟩
  by_cases hg : g∈A
  · exact min ⟨g,hg⟩ (Finset.mem_univ _)
  · have far : 2*dist x y < dist x (g • x) := lt_of_not_ge hg
    have best : f i≤dist x y := by simpa [f,one] using min one (Finset.mem_univ _)
    apply best.trans
    linarith [dist_triangle x y (g • x),dist_comm y (g • x)]

theorem deck_reindex {δ : ℝ} (h : ThickAction G δ) (x y : ℍ) (a b : G) :
    orbitD G (a • x) (b • y)=orbitD G x y := by
  have eq (g : G) : dist (g • a • x) (b • y)=dist ((b⁻¹*g*a) • x) y := by
    rw [←(h.iso b).dist_eq ((b⁻¹*g*a) • x) y]
    simp only [←mul_smul];group
  unfold orbitD;congr 1;ext t
  constructor
  · rintro ⟨g,rfl⟩;exact ⟨_,(eq g).symm⟩
  · rintro ⟨g,rfl⟩
    refine ⟨b*g*a⁻¹,?_⟩
    dsimp only
    rw [eq,show b⁻¹*(b*g*a⁻¹)*a=g by group]

theorem deck_project {δ : ℝ} (h : ThickAction G δ) (x y : ℍ) :
    quotientD G (projectDeck G x) (projectDeck G y)=orbitD G x y := by
  have rep (v : ℍ) : projectDeck G v = projectDeck G (projectDeck G v).out := (Quotient.out_eq _).symm
  obtain ⟨a,ha⟩ : ∃ g : G,g • x=(projectDeck G x).out := Quotient.exact (rep x)
  obtain ⟨b,hb⟩ : ∃ g : G,g • y=(projectDeck G y).out := Quotient.exact (rep y)
  unfold quotientD;rw [←ha,←hb,deck_reindex h]

theorem rep_distance {δ : ℝ} (h : ThickAction G δ) {x y : DeckQuotient G} {u v : ℍ}
    (hu : projectDeck G u=x) (hv : projectDeck G v=y) : orbitD G u v=quotientD G x y := by
  rw [←hu,←hv,deck_project h]

theorem move_rep (x : ℍ) (g : G) : projectDeck G (g • x)=projectDeck G x :=
  Eq.symm (Quotient.sound (show (deckRel G).r x (g • x) from ⟨g,rfl⟩))

theorem deck_triangle {δ : ℝ} (h : ThickAction G δ) (x y z : ℍ) : orbitD G x z≤orbitD G x y+orbitD G y z := by
  obtain ⟨a,ha⟩:=deck_min h x y
  obtain ⟨b,hb⟩:=deck_min h y z
  rw [ha,hb]
  apply (deck_le _ _ _ (b*a)).trans
  rw [mul_smul,←(h.iso b).dist_eq (a • x) y]
  exact dist_triangle _ _ _

theorem deck_symmetric {δ : ℝ} (h : ThickAction G δ) (x y : ℍ) : orbitD G x y=orbitD G y x := by
  suffices ∀ x y : ℍ,orbitD G x y≤orbitD G y x by exact le_antisymm (this ..) (this ..)
  intro x y
  obtain ⟨g,hg⟩:=deck_min h y x
  rw [hg]
  apply (deck_le _ _ _ g⁻¹).trans_eq
  rw [←(h.iso g).dist_eq]
  simp [dist_comm]

/-- The intrinsic metric on the isometric deck quotient is the infimum over lifts. -/
def quotientMetric {δ : ℝ} (h : ThickAction G δ) : MetricSpace (DeckQuotient G) where
  dist := quotientD G
  dist_self x := by
    obtain ⟨g,eq⟩:=deck_min h x.out x.out
    exact le_antisymm (by simpa [quotientD] using deck_le G x.out x.out 1) (by change 0≤orbitD G _ _;rw [eq];exact dist_nonneg)
  dist_comm x y := deck_symmetric h x.out y.out
  dist_triangle x y z := deck_triangle h x.out y.out z.out
  eq_of_dist_eq_zero := by
    intro x y zero
    obtain ⟨g,eq⟩:=deck_min h x.out y.out
    have e := dist_eq_zero.mp (eq.symm.trans zero)
    have hit : projectDeck G x.out = projectDeck G y.out := Quotient.sound (show (deckRel G).r _ _ from ⟨g,e⟩)
    exact x.out_eq.symm.trans (hit.trans y.out_eq)

end QuotientBallTraces

namespace QuotientBallTraces
open Finset Module
abbrev Four := Fin 4 → ℝ

/-- The strict dichotomies of finitely many feature vectors. -/
def signs {ι : Type*} [Fintype ι] (f : ι→Four) : Finset (Finset ι) := by
  classical
  exact univ.filter fun s => ∃ L : Four→ₗ[ℝ] ℝ,∀ i,(i∈s→L (f i)<0) ∧ (i∉s→0<L (f i))

theorem mem_signs {ι : Type*} [Fintype ι] {f : ι→Four} {s : Finset ι} :
    s∈signs f ↔ ∃ L : Four→ₗ[ℝ] ℝ,∀ i,(i∈s→L (f i)<0) ∧ (i∉s→0<L (f i)) := by
  classical
  simp [signs]

/-- Shattering a subset by homogeneous linear signs forces linear independence of its
feature vectors, even when the original indexing contains duplicates. -/
theorem signs_independent {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι→Four} {s : Finset ι}
    (h : (signs f).Shatters s) : LinearIndependent ℝ (fun i : s=>f i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c eq
  let neg := (univ.filter fun i : s => c i<0).image (fun i : s=>(i:ι))
  have sub : neg⊆s := by rintro i hi;obtain ⟨j,_,rfl⟩:=mem_image.mp hi;exact j.property
  obtain ⟨u,hu,eu⟩ := h sub
  obtain ⟨L,lh⟩ := mem_signs.mp hu
  have code (i : s) : (i:ι)∈u ↔ c i<0 := by
    have e : ((i:ι)∈s∩u) ↔ (i:ι)∈neg := by rw [eu]
    simpa [i.property,neg] using e
  have term (i : s) : 0≤c i*L (f i) := by
    rcases lt_or_ge (c i) 0 with hn|nn
    · exact mul_nonneg_of_nonpos_of_nonpos hn.le ((lh i).1 ((code i).mpr hn)).le
    · exact mul_nonneg nn ((lh i).2 (fun hi=>nn.not_gt ((code i).mp hi))).le
  have sum : ∑ i,c i*L (f i)=0 := by simpa using congrArg L eq
  intro i
  have zero := (sum_eq_zero_iff_of_nonneg (fun j _=>term j)).mp sum i (mem_univ _)
  by_contra ne
  apply (mul_ne_zero ne ?_) zero
  by_cases hi : (i:ι)∈u
  · exact ((lh i).1 hi).ne
  · exact ((lh i).2 hi).ne'

theorem signs_vc {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι→Four) : (signs f).vcDim≤4 := by
  classical
  apply Finset.sup_le
  intro s hs
  simpa [Four] using (signs_independent (Finset.mem_shatterer.mp hs)).fintype_card_le_finrank

theorem signs_count {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι→Four) :
    (signs f).card ≤ 5*(Fintype.card ι+1)^4 := by
  classical
  have n := Fintype.card ι
  have h := ((signs f).card_le_card_shatterer).trans (signs f).card_shatterer_le_sum_vcDim
  apply h.trans
  calc
    _ ≤ ∑ _k ∈ Finset.Iic (signs f).vcDim,(Fintype.card ι+1)^4 := by
      apply Finset.sum_le_sum
      intro k hk
      have kle : k≤4 := (Finset.mem_Iic.mp hk).trans (signs_vc f)
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : Fintype.card ι≤Fintype.card ι+1) k).trans
        (Nat.pow_le_pow_right (by omega) kle))
    _ ≤ _ := by
      simp only [sum_const,Nat.card_Iic,nsmul_eq_mul]
      gcongr
      have hv:=signs_vc f
      exact_mod_cast (show (signs f).vcDim+1≤5 by omega)

end QuotientBallTraces

namespace QuotientBallTraces
open Real Finset Filter Topology
open scoped UpperHalfPlane
def test (closed : Bool) (x r : ℝ) : Prop := if closed then x≤r else x<r
instance (b : Bool) (x r : ℝ) : Decidable (test b x r) := Classical.propDecidable _
def feature (z : ℍ) : Four := ![z.re^2+z.im^2,z.re,z.im,1]
def diskL (z : ℍ) (r : ℝ) : Four→ₗ[ℝ] ℝ :=
  LinearMap.proj 0-(2*z.re) • LinearMap.proj 1-(2*z.im*cosh r) • LinearMap.proj 2+
    (z.re^2+z.im^2) • LinearMap.proj 3

theorem diskL_eval (z w : ℍ) (r : ℝ) :
    diskL w r (feature z)=2*z.im*w.im*(cosh (dist z w)-cosh r) := by
  rw [UpperHalfPlane.cosh_dist']
  simp [diskL,feature]
  field_simp [z.im_pos.ne',w.im_pos.ne'];ring

theorem disk_test (b : Bool) (z w : ℍ) {r : ℝ} (hr : 0≤r) :
    test b (dist z w) r ↔ test b (diskL w r (feature z)) 0 := by
  have C : 0<2*z.im*w.im := by positivity
  cases b <;> simp only [test,Bool.false_eq_true,ite_false,ite_true,diskL_eval]
  · have eq : (cosh (dist z w)<cosh r) ↔ dist z w<r := by rw [Real.cosh_lt_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg hr]
    rw [←eq]
    exact ⟨fun h=>mul_neg_of_pos_of_neg C (sub_neg.mpr h),fun h=>by by_contra! no;exact (mul_nonneg C.le (sub_nonneg.mpr no)).not_gt h⟩
  · have eq : (cosh (dist z w)≤cosh r) ↔ dist z w≤r := by rw [Real.cosh_le_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg hr]
    rw [←eq]
    exact ⟨fun h=>mul_nonpos_of_nonneg_of_nonpos C.le (sub_nonpos.mpr h),fun h=>by by_contra! no;exact h.not_gt (mul_pos C (sub_pos.mpr no))⟩

theorem ball_pattern {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Bool) (z : ι→ℍ) (w : ℍ)
    {r : ℝ} (hr : 0≤r) :
    (univ.filter fun i=>test b (dist (z i) w) r)∈signs (feature ∘ z) := by
  classical
  let L := diskL w r
  let f (i : ι) := L (feature (z i))
  have ev (i : ι) : ∀ᶠ ε : ℝ in 𝓝[>] 0,f i≠0 → ε < |f i| := by
    by_cases h : f i=0
    · simp [h]
    · exact ((eventually_lt_nhds (abs_pos.mpr h)).filter_mono nhdsWithin_le_nhds).mono fun x hx _=>hx
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε := self_mem_nhdsWithin
  obtain ⟨ε,ep,avoid⟩ := (pos.and (Filter.eventually_all.mpr ev)).exists
  rw [mem_signs]
  let bias : Four→ₗ[ℝ] ℝ := LinearMap.proj 3
  have bb (i : ι) : bias (feature (z i))=1 := rfl
  cases b
  · refine ⟨L+ε • bias,fun i=>?_⟩
    simp only [mem_filter,mem_univ,true_and]
    rw [disk_test false (z i) w hr]
    simp only [test,Bool.false_eq_true,ite_false]
    change (f i<0 → f i+ε*1<0) ∧ (¬f i<0 → 0<f i+ε*1)
    constructor
    · intro h;have e:=avoid i h.ne;rw [abs_of_neg h] at e;linarith
    · intro h;linarith
  · refine ⟨L-ε • bias,fun i=>?_⟩
    simp only [mem_filter,mem_univ,true_and]
    rw [disk_test true (z i) w hr]
    simp only [test,ite_true]
    change (f i≤0 → f i-ε*1<0) ∧ (¬f i≤0 → 0<f i-ε*1)
    constructor
    · intro h;linarith
    · intro h;have e:=avoid i (lt_of_not_ge h).ne';rw [abs_of_pos (lt_of_not_ge h)] at e;linarith

/-- The four homogeneous coefficients give a degree-four trace bound for all radii and
centers tested against finitely many permitted hyperbolic lifts of each probe. -/
theorem lift_trace_count {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : ι→κ→ℍ) (b : Bool) (A : Finset (Finset ι))
    (realized : ∀ s∈A,∃ w : ℍ,∃ r:ℝ,0≤r ∧ ∀i,i∈s ↔ ∃ j,test b (dist (p i j) w) r) :
    A.card≤5*(Fintype.card ι*Fintype.card κ+1)^4 := by
  classical
  let Z (k : ι×κ) := p k.1 k.2
  have sub : A⊆(signs (feature ∘ Z)).image (fun u=>u.image Prod.fst) := by
    intro s hs
    obtain ⟨w,r,rp,eq⟩:=realized s hs
    refine mem_image.mpr ⟨_,ball_pattern b Z w rp,?_⟩
    ext i
    rw [eq]
    constructor
    · intro h
      obtain ⟨⟨k,j⟩,hit,rfl⟩ := mem_image.mp h
      exact ⟨j,(mem_filter.mp hit).2⟩
    · rintro ⟨j,h⟩
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  simpa using ((card_le_card sub).trans card_image_le).trans (signs_count (feature ∘ Z))

end QuotientBallTraces

namespace QuotientBallTraces
open Real
/-- Inverting the degree-four trace bound uniformly in the number of possible lifts. -/
theorem trace_log_bound {m M : ℕ} (h : 2^m≤1+5*(m*M+1)^4) :
    (m:ℝ) ≤ 300*(1+log ((M:ℝ)+1)) := by
  have hv : (2:ℝ)^m ≤ 1+5*((m:ℝ)*(M:ℝ)+1)^4 := by exact_mod_cast h
  have mp : 0<(m:ℝ)+1 := by positivity
  have Mp : 0<(M:ℝ)+1 := by positivity
  have c : (m:ℝ)*(M:ℝ)+1 ≤ (m+1)*(M+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) M]
  have p := pow_le_pow_left₀ (show 0≤(m:ℝ)*M+1 by positivity) c 4
  have one : (1:ℝ) ≤ ((m:ℝ)*M+1)^4 := by exact one_le_pow₀ (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) M)])
  have up : (2:ℝ)^m≤6*(((m:ℝ)+1)*((M:ℝ)+1))^4 := by linarith
  have logb := log_le_log (show 0<(2:ℝ)^m by positivity) up
  rw [log_pow,log_mul (by norm_num) (pow_pos (mul_pos mp Mp) 4).ne',log_pow,log_mul mp.ne' Mp.ne'] at logb
  have lg := log_le_sub_one_of_pos (div_pos mp (show (0:ℝ)<16 by norm_num))
  rw [log_div mp.ne' (by norm_num)] at lg
  have six := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)
  have sixteen := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
  have lower := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) m)
  have ln := log_nonneg (show (1:ℝ)≤M+1 by linarith [Nat.cast_nonneg (α:=ℝ) M])
  push_cast at logb
  nlinarith

end QuotientBallTraces

namespace QuotientBallTraces
open Real Set Finset UpperHalfPlane
open scoped UpperHalfPlane
theorem test_le_inc {x r : ℝ} (c : Bool) (h : test c x r) : x≤r := by cases c;exact h.le;exact h
theorem test_down {x y r : ℝ} (c : Bool) (xy : x≤y) (h : test c y r) : test c x r := by cases c;exact xy.trans_lt h;exact xy.trans h

theorem grid_log_upper {D δ : ℝ} (dp : 0<δ) (D0 : 0≤D) :
    log (((gridN D δ:ℕ):ℝ)^2+1) ≤ 2*log (16/sinh (δ/2)+2)+4*D := by
  let a:=16/sinh (δ/2)+2
  have cp : 0<sinh (δ/2) := sinh_pos_iff.mpr (by linarith)
  have ap : 1<a := by dsimp [a];linarith [div_pos (show (0:ℝ)<16 by norm_num) cp]
  let E:=exp D
  have ep : 0<E := exp_pos _
  have e1 : 1≤E := one_le_exp_iff.mpr D0
  have step := Nat.floor_le (show 0≤4*(boxScale D)^2/sinh (δ/2) by positivity)
  have N : ((gridN D δ:ℕ):ℝ)+1 ≤ a*E^2 := by
    dsimp [gridN];push_cast
    dsimp [a,E,boxScale] at *
    rw [show 4*(2*exp D)^2/sinh (δ/2) = (16/sinh (δ/2))*(exp D)^2 by ring] at step ⊢
    nlinarith [one_le_pow₀ (n:=2) e1]
  have nn : (0:ℝ)≤gridN D δ := by positivity
  have hi : ((gridN D δ:ℕ):ℝ)^2+1 ≤ (a*E^2)^2 := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0≤((gridN D δ:ℕ):ℝ)+1) N 2]
  have logb := log_le_log (show 0<((gridN D δ:ℕ):ℝ)^2+1 by positivity) hi
  rw [log_pow,log_mul (by linarith : a≠0) (pow_pos ep 2).ne',log_pow] at logb
  dsimp [a,E] at logb
  rw [Real.log_exp] at logb
  linarith

/-- Uniform linear growth of the radius-at-most-R ball VC dimension on every hyperbolic
deck quotient with a fixed positive lower bound on deck displacement. Orientability,
compactness, and finite generation of the deck group are unnecessary. -/
theorem thick_quotient_linear (δ : ℝ) (dp : 0<δ) :
    ∃ C : ℝ,0<C ∧ ∀ (G : Type*) [Group G] [MulAction G ℍ] (h : ThickAction G δ)
      (closed : Bool) (R : ℝ),0≤R → ∀ m (p : Fin m→DeckQuotient G),
      (∀ S : Finset (Fin m),∃ q : DeckQuotient G,∃ r : ℝ,0≤r ∧ r≤R ∧
        ∀ i,i∈S ↔ test closed (quotientD G (p i) q) r) → (m:ℝ)≤C*(1+R) := by
  classical
  let K := log (16/sinh (δ/2)+2)
  have cp : 0<sinh (δ/2) := sinh_pos_iff.mpr (by linarith)
  have kp : 0≤K := log_nonneg (by have := div_pos (show (0:ℝ)<16 by norm_num) cp;linarith)
  refine ⟨300*(17+2*K),by positivity,?_⟩
  intro G _ _ h closed R R0 m p sh
  obtain ⟨q0,r0,rp,rR,full⟩ := sh univ
  let a := q0.out
  have lift (i : Fin m) : ∃ u : ℍ,projectDeck G u=p i ∧ dist u a≤R := by
    obtain ⟨g,hg⟩:=deck_min h (p i).out a
    have near := (test_le_inc closed ((full i).mp (mem_univ _))).trans rR
    change orbitD G (p i).out a≤R at near
    exact ⟨g • (p i).out,(move_rep _ _).trans (p i).out_eq,hg ▸ near⟩
  choose u proj near using lift
  let T := candidates G a (4*R)
  letI : Finite T := candidates_finite h a (by positivity)
  letI : Fintype T := Fintype.ofFinite _
  let P (i : Fin m) (g : T) := g.val • u i
  let A := (univ : Finset (Finset (Fin m))).erase ∅
  have count := lift_trace_count P closed A (by
    intro S hS
    obtain ⟨q,r,rp,rR,lab⟩:=sh S
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    have qeq (w : ℍ) (hw : projectDeck G w=q) i : orbitD G (u i) w=quotientD G (p i) q := rep_distance h (proj i) hw
    have jq := (test_le_inc closed ((lab j).mp hj)).trans rR
    obtain ⟨g,min⟩:=deck_min h (u j) q.out
    have gu : dist (g • u j) q.out≤R := by rw [←min,qeq _ q.out_eq];exact jq
    let w:=g⁻¹ • q.out
    have wrep : projectDeck G w=q := (move_rep ..).trans q.out_eq
    have uw : dist (u j) w≤R := by
      rw [←(h.iso g).dist_eq]
      simpa [w] using gu
    have aw : dist a w≤2*R := by linarith [dist_triangle a (u j) w,dist_comm a (u j),near j]
    refine ⟨w,r,rp,fun i=>?_⟩
    rw [lab,←qeq _ wrep]
    constructor
    · intro hit
      obtain ⟨g,eq⟩:=deck_min h (u i) w
      have d := (test_le_inc closed (eq ▸ hit)).trans rR
      have disp : dist a (g • a)≤4*R := by
        have v := dist_triangle4 a w (g • u i) (g • a)
        rw [(h.iso g).dist_eq,dist_comm w (g • u i)] at v
        linarith [near i]
      exact ⟨⟨g,disp⟩,eq ▸ hit⟩
    · rintro ⟨g,t⟩;exact test_down closed (deck_le _ _ _ g.val) t)
  have ntr : 2^m≤1+5*(m*Fintype.card T+1)^4 := by
    have eq : A.card+1=2^m := by
      dsimp [A]
      rw [Finset.card_erase_add_one (mem_univ _)]
      simp
    simp only [Fintype.card_fin] at count;omega
  have result := trace_log_bound ntr
  have bound := candidates_card h a (show 0≤4*R by positivity)
  have bound' : (Fintype.card T:ℝ)+1≤((gridN (4*R) δ:ℕ):ℝ)^2+1 := by exact_mod_cast Nat.add_le_add_right bound 1
  have logM := (log_le_log (by positivity : 0<(Fintype.card T:ℝ)+1) bound').trans (grid_log_upper dp (by positivity))
  change _≤2*K+4*(4*R) at logM
  nlinarith [mul_nonneg kp R0]

end QuotientBallTraces

namespace QuotientBallTraces
open Real UpperHalfPlane Set
open scoped UpperHalfPlane
inductive CylinderKind | parabolic | axial
  deriving DecidableEq

def translate (k : CylinderKind) (s : ℝ) (z : ℍ) : ℍ :=
  match k with
  | .parabolic => s +ᵥ z
  | .axial => (⟨exp s,exp_pos _⟩ : {x : ℝ//0<x}) • z

def axisCoord (k : CylinderKind) (z : ℍ) : ℝ :=
  match k with
  | .parabolic => z.re
  | .axial => log ‖(z:ℂ)‖

theorem action_iso (k : CylinderKind) (s : ℝ) : Isometry (translate k s) := by
  cases k
  · exact UpperHalfPlane.isometry_real_vadd _
  · exact UpperHalfPlane.isometry_pos_mul _

theorem action_zero (k : CylinderKind) (z : ℍ) : translate k 0 z=z := by
  cases k
  · exact zero_vadd _ _
  · apply UpperHalfPlane.ext <;> simp [translate]

theorem action_add (k : CylinderKind) (s t : ℝ) (z : ℍ) :
    translate k (s+t) z=translate k s (translate k t z) := by
  cases k
  · exact add_vadd _ _ _
  · apply UpperHalfPlane.ext
    simp [translate,Real.exp_add,mul_smul]

theorem axis_shift (k : CylinderKind) (s : ℝ) (z : ℍ) : axisCoord k (translate k s z) = s+axisCoord k z := by
  cases k
  · simp [axisCoord,translate]
  · change log ‖(exp s : ℝ) • (z:ℂ)‖ = s + log ‖(z:ℂ)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.log_mul (exp_pos _).ne' (norm_pos_iff.mpr z.ne_zero).ne',log_exp]

theorem axial_formula (s : ℝ) (z w : ℍ) :
    2*z.im*w.im*cosh (dist (translate .axial s z) w)=
      2*‖(z:ℂ)‖*‖(w:ℂ)‖*cosh (s+axisCoord .axial z-axisCoord .axial w)-2*z.re*w.re := by
  have zz : ‖(z:ℂ)‖^2=z.re^2+z.im^2 := by simp only [Complex.sq_norm,Complex.normSq_apply,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im];ring
  have ww : ‖(w:ℂ)‖^2=w.re^2+w.im^2 := by simp only [Complex.sq_norm,Complex.normSq_apply,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im];ring
  have a:=norm_pos_iff.mpr z.ne_zero
  have b:=norm_pos_iff.mpr w.ne_zero
  rw [UpperHalfPlane.cosh_dist']
  simp only [translate,UpperHalfPlane.pos_real_re,UpperHalfPlane.pos_real_im]
  have p : exp (s+axisCoord .axial z-axisCoord .axial w)=exp s*‖(z:ℂ)‖/‖(w:ℂ)‖ := by
    simp [axisCoord,Real.exp_sub,Real.exp_add,Real.exp_log a,Real.exp_log b]
  rw [Real.cosh_eq,Real.exp_neg,p]
  field_simp [(exp_pos s).ne',z.im_pos.ne',w.im_pos.ne',a.ne',b.ne']
  nlinarith only [congrArg (fun x : ℝ=>(exp s)^2*x) zz,ww]

theorem nearer_translate (k : CylinderKind) (z w : ℍ) (s t : ℝ)
    (h : |s+axisCoord k z-axisCoord k w|≤|t+axisCoord k z-axisCoord k w|) :
    dist (translate k s z) w ≤ dist (translate k t z) w := by
  apply Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg |>.mp
  cases k
  · rw [UpperHalfPlane.cosh_dist',UpperHalfPlane.cosh_dist']
    simp only [translate,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only [axisCoord] at h
    have a := sq_le_sq.mpr h
    linarith
  · have a := axial_formula s z w
    have b := axial_formula t z w
    have hc := Real.cosh_le_cosh.mpr h
    have pos : 0<2*z.im*w.im := by positivity
    apply le_of_mul_le_mul_left (a.trans_le ((sub_le_sub_right (mul_le_mul_of_nonneg_left hc (by positivity)) _).trans_eq b.symm)) pos

def turn : Fin 3→ℤ := ![-1,0,1]

theorem three_nearest (k : CylinderKind) (z w : ℍ) {L : ℝ} (Lp : 0<L)
    (zs : axisCoord k z∈Ico 0 L) (ws : axisCoord k w∈Ico 0 L) (n : ℤ) :
    ∃ j : Fin 3, dist (translate k ((turn j:ℝ)*L) z) w≤dist (translate k ((n:ℝ)*L) z) w := by
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · refine ⟨0,nearer_translate k z w _ _ ?_⟩
    have hn' : (n:ℝ)≤-1 := by exact_mod_cast (show n≤-1 from Int.le_sub_one_of_lt hn)
    have H := mul_le_mul_of_nonneg_right hn' Lp.le
    change |((-1:ℤ):ℝ)*L+_-_| ≤ _
    push_cast
    rw [abs_of_nonpos (by linarith [zs.2,ws.1]),abs_of_nonpos (by linarith [zs.2,ws.1])]
    linarith
  · exact ⟨1,le_rfl⟩
  · refine ⟨2,nearer_translate k z w _ _ ?_⟩
    have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n from Int.add_one_le_of_lt hn)
    have H := mul_le_mul_of_nonneg_right hn' Lp.le
    change |((1:ℤ):ℝ)*L+_-_| ≤ _
    push_cast
    rw [abs_of_nonneg (by linarith [ws.2,zs.1]),abs_of_nonneg (by linarith [ws.2,zs.1])]
    linarith

end QuotientBallTraces

namespace QuotientBallTraces
open Real Set UpperHalfPlane
open scoped UpperHalfPlane
def step (k : CylinderKind) (L : ℝ) (n : ℤ) := translate k ((n:ℝ)*L)
theorem step_zero (k : CylinderKind) (L : ℝ) (z : ℍ) : step k L 0 z=z := by simp [step,action_zero]
theorem step_add (k : CylinderKind) (L : ℝ) (i j : ℤ) (z : ℍ) : step k L (i+j) z=step k L i (step k L j z) := by simp [step,add_mul,action_add]
theorem step_dist (k : CylinderKind) (L : ℝ) (i j n : ℤ) (z w : ℍ) :
    dist (step k L n (step k L i z)) (step k L j w)=dist (step k L (n+i-j) z) w := by
  have e : step k L n (step k L i z) = step k L j (step k L (n+i-j) z) := by
    rw [←step_add,←step_add];congr 1;omega
  rw [e];exact (action_iso k _).dist_eq _ _

def orbitDistance (k : CylinderKind) (L : ℝ) (z w : ℍ) := sInf (Set.range fun n : ℤ=>dist (step k L n z) w)
theorem orbit_le (k : CylinderKind) (L : ℝ) (z w : ℍ) (n : ℤ) : orbitDistance k L z w≤dist (step k L n z) w :=
  csInf_le ⟨0,by rintro _ ⟨i,rfl⟩;exact dist_nonneg⟩ ⟨n,rfl⟩
theorem orbit_shift (k : CylinderKind) (L : ℝ) (i j : ℤ) (z w : ℍ) :
    orbitDistance k L (step k L i z) (step k L j w)=orbitDistance k L z w := by
  unfold orbitDistance;congr 1;ext x
  constructor
  · rintro ⟨n,rfl⟩;exact ⟨n+i-j,(step_dist ..).symm⟩
  · rintro ⟨n,rfl⟩
    refine ⟨n-i+j,?_⟩
    dsimp only;rw [step_dist,show n-i+j+i-j=n by omega]

def orbitRel (k : CylinderKind) (L : ℝ) : Setoid ℍ where
  r x y := ∃ n : ℤ,step k L n x=y
  iseqv := ⟨fun x=>⟨0,step_zero ..⟩,by
      rintro x y ⟨n,rfl⟩;exact ⟨-n,by rw [←step_add,neg_add_cancel,step_zero]⟩,by
      rintro x y z ⟨n,rfl⟩ ⟨m,rfl⟩;exact ⟨m+n,step_add ..⟩⟩
abbrev Length := {L : ℝ//0<L}
abbrev Cylinder (k : CylinderKind) (L : Length) := Quotient (orbitRel k L.val)
def quotientMap (k : CylinderKind) (L : Length) (z : ℍ) : Cylinder k L := Quotient.mk _ z
def liftPoint {k : CylinderKind} {L : Length} (x : Cylinder k L) :=
  step k L.val (-⌊axisCoord k x.out/L.val⌋) x.out
theorem liftPoint_strip {k : CylinderKind} {L : Length} (x : Cylinder k L) : axisCoord k (liftPoint x)∈Ico 0 L.val := by
  simp only [liftPoint,step,axis_shift,Int.cast_neg]
  constructor <;> linarith [Int.sub_floor_div_mul_nonneg (axisCoord k x.out) L.property,Int.sub_floor_div_mul_lt (axisCoord k x.out) L.property]
theorem quotient_lift {k : CylinderKind} {L : Length} (x : Cylinder k L) : quotientMap k L (liftPoint x)=x := by
  apply Eq.trans _ x.out_eq
  apply Quotient.sound
  exact ⟨⌊axisCoord k x.out/L.val⌋,by unfold liftPoint;rw [←step_add,add_neg_cancel,step_zero]⟩

def cylinderDistance {k : CylinderKind} {L : Length} (x y : Cylinder k L) := orbitDistance k L.val (liftPoint x) (liftPoint y)
theorem cylinder_min {k : CylinderKind} {L : Length} (x y : Cylinder k L) :
    ∃ j : Fin 3,cylinderDistance x y=dist (step k L.val (turn j) (liftPoint x)) (liftPoint y) := by
  classical
  let f (j : Fin 3) := dist (step k L.val (turn j) (liftPoint x)) (liftPoint y)
  obtain ⟨j,_,min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨j,le_antisymm (orbit_le _ _ _ _ _) (le_csInf (Set.range_nonempty _) ?_)⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨i,hi⟩ := three_nearest k _ _ L.property (liftPoint_strip x) (liftPoint_strip y) n
  exact (min i (Finset.mem_univ _)).trans hi

theorem cylinder_projection (k : CylinderKind) (L : Length) (z w : ℍ) :
    cylinderDistance (quotientMap k L z) (quotientMap k L w)=orbitDistance k L.val z w := by
  have eq (v : ℍ) : quotientMap k L v=quotientMap k L (liftPoint (quotientMap k L v)) := (quotient_lift _).symm
  obtain ⟨i,hi⟩ : ∃ i : ℤ,step k L.val i z=liftPoint (quotientMap k L z) := Quotient.exact (eq z)
  obtain ⟨j,hj⟩ : ∃ j : ℤ,step k L.val j w=liftPoint (quotientMap k L w) := Quotient.exact (eq w)
  unfold cylinderDistance
  rw [←hi,←hj,orbit_shift]

theorem cylinder_symmetric {k : CylinderKind} {L : Length} (x y : Cylinder k L) : cylinderDistance x y=cylinderDistance y x := by
  suffices ∀ u v : Cylinder k L,cylinderDistance u v≤cylinderDistance v u by exact le_antisymm (this x y) (this y x)
  intro u v
  obtain ⟨j,min⟩ := cylinder_min v u
  have bound := orbit_le k L.val (liftPoint u) (liftPoint v) (-turn j)
  rw [min]
  refine bound.trans_eq ?_
  rw [← (action_iso k ((turn j:ℝ)*L.val)).dist_eq]
  change dist (step k L.val (turn j) (step k L.val (-turn j) (liftPoint u))) (step k L.val (turn j) (liftPoint v))=_
  rw [←step_add,add_neg_cancel,step_zero,dist_comm]
instance (k : CylinderKind) (L : Length) : MetricSpace (Cylinder k L) where
  dist := cylinderDistance
  dist_self x := by
    obtain ⟨j,h⟩:=cylinder_min x x
    have le := orbit_le k L.val (liftPoint x) (liftPoint x) 0
    rw [step_zero,dist_self] at le
    exact le_antisymm le (h.symm ▸ dist_nonneg)
  dist_comm := cylinder_symmetric
  dist_triangle x y z := by
    obtain ⟨i,h⟩:=cylinder_min x y
    obtain ⟨j,g⟩:=cylinder_min y z
    have a:=orbit_le k L.val (liftPoint x) (liftPoint z) (turn j+turn i)
    rw [step_add] at a
    rw [h,g]
    apply a.trans
    simpa only [step,(action_iso k ((turn j:ℝ)*L.val)).dist_eq] using
      dist_triangle (step k L.val (turn j) (step k L.val (turn i) (liftPoint x))) (step k L.val (turn j) (liftPoint y)) (liftPoint z)
  eq_of_dist_eq_zero := by
    intro x y zero
    obtain ⟨j,h⟩:=cylinder_min x y
    have eq := dist_eq_zero.mp (h.symm.trans zero)
    rw [←quotient_lift x,←quotient_lift y]
    exact Quotient.sound ⟨turn j,eq⟩

end QuotientBallTraces

namespace QuotientBallTraces
open Real Set Finset
open scoped UpperHalfPlane
theorem test_mono {a b r : ℝ} (closed : Bool) (le : a≤b) (hit : test closed b r) : test closed a r := by
  cases closed
  · exact le.trans_lt hit
  · exact le.trans hit

theorem cylinder_test {k : CylinderKind} {L : Length} (c : Bool) (x y : Cylinder k L) (r : ℝ) :
    test c (dist x y) r ↔ ∃ j : Fin 3,test c (dist (step k L.val (turn j) (liftPoint x)) (liftPoint y)) r := by
  constructor
  · obtain ⟨j,e⟩:=cylinder_min x y
    intro h;exact ⟨j,e ▸ h⟩
  · rintro ⟨j,hit⟩
    exact test_mono c (orbit_le _ _ _ _ _) hit

/-- On every parabolic cylinder and every axial cylinder, all radii together have a
uniform finite shattering bound. The circumference or translation length is arbitrary. -/
theorem cylinders_finite_vc (k : CylinderKind) (L : Length) (c : Bool) {m : ℕ}
    (p : Fin m→Cylinder k L)
    (sh : ∀ S : Finset (Fin m),∃ z : Cylinder k L,∃ r : ℝ,0≤r ∧ ∀ i,i∈S ↔ test c (dist (p i) z) r) :
    m≤1500 := by
  classical
  let P (i : Fin m) (j : Fin 3) := step k L.val (turn j) (liftPoint (p i))
  have h := lift_trace_count P c univ (by
    intro S _
    obtain ⟨z,r,hr,lab⟩:=sh S
    exact ⟨liftPoint z,r,hr,fun i=>(lab i).trans (cylinder_test c (p i) z r)⟩)
  have count : 2^m≤5*(m*3+1)^4 := by simpa using h
  have d:=trace_log_bound (m:=m) (M:=3) (by omega)
  norm_num at d
  have b:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  exact_mod_cast (show (m:ℝ)≤1500 by linarith)

/-- The unrestricted disk range space on the hyperbolic plane already satisfies the
four-dimensional homogeneous sign bound. -/
theorem plane_vc_le_four (c : Bool) {m : ℕ} (p : Fin m→ℍ)
    (sh : ∀ S : Finset (Fin m),∃ z : ℍ,∃ r : ℝ,0≤r ∧ ∀i,i∈S ↔ test c (dist (p i) z) r) :
    m≤4 := by
  classical
  have full : (signs (feature ∘ p)).Shatters univ := by
    intro S _
    obtain ⟨z,r,hr,lab⟩:=sh S
    have eq : (univ.filter fun i=>test c (dist (p i) z) r)=S := by ext i;simp [←lab i]
    exact ⟨S,eq ▸ ball_pattern c p z hr,univ_inter _⟩
  simpa using full.card_le_vcDim.trans (signs_vc _)

end QuotientBallTraces
