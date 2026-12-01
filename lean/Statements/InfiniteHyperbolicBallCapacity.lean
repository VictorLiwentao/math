module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

namespace InfiniteSchottky
open Real UpperHalfPlane
open scoped UpperHalfPlane

def mark (x : ℝ) : ℍ := .mk ⟨x,1⟩ zero_lt_one
abbrev Radius := {t : ℝ // 0<t}
def denom (a : ℝ) (z : ℍ) := (z.re-a)^2+z.im^2
theorem denom_pos (a : ℝ) (z : ℍ) : 0<denom a z := by unfold denom; positivity

/-- Pairing transformation for Euclidean semicircles of the same radius. -/
def pairMap (t : Radius) (a b : ℝ) (z : ℍ) : ℍ :=
  b +ᵥ ((⟨t.val^2,sq_pos_of_pos t.property⟩ : {s : ℝ//0<s}) • (ModularGroup.S • ((-a) +ᵥ z)))

theorem pairMap_iso (t : Radius) (a b : ℝ) : Isometry (pairMap t a b) := by
  have J : Isometry (fun z => ModularGroup.S • z : ℍ → ℍ) := by
    refine Isometry.of_dist_eq fun y₁ y₂ => ?_
    have h₁ : 0 ≤ y₁.im*y₂.im := by positivity
    have h₂ : ‖(y₁*y₂ : ℂ)‖ ≠ 0 := by simp [y₁.ne_zero,y₂.ne_zero]
    simp_rw [modular_S_smul, inv_neg, UpperHalfPlane.dist_eq, dist_neg_neg,
      dist_inv_inv₀ y₁.ne_zero y₂.ne_zero, mk_im, Complex.neg_im, Complex.inv_im, coe_im, neg_div, neg_neg,
      div_mul_div_comm, ← Complex.normSq_mul, Real.sqrt_div h₁, ← Complex.norm_def, mul_div (2 : ℝ)]
    rw [div_div_div_comm, ← norm_mul, div_self h₂, div_one]
  exact (isometry_real_vadd _).comp ((isometry_pos_mul _).comp (J.comp (isometry_real_vadd _)))

theorem pair_coef (t : Radius) (a b : ℝ) (z : ℍ) :
    ((pairMap t a b z):ℂ) = (b:ℂ) - (t.val:ℂ)^2 / ((z:ℂ)-(a:ℂ)) := by
  unfold pairMap
  rw [modular_S_smul]
  simp [UpperHalfPlane.coe_vadd,UpperHalfPlane.coe_pos_real_smul,
    Complex.real_smul,div_eq_mul_inv,sub_eq_add_neg,add_comm,add_left_comm]
  rw [show (a:ℂ) + -(z:ℂ) = -((z:ℂ) + -(a:ℂ)) by ring,inv_neg,mul_neg]

theorem pair_coords (t : Radius) (a b : ℝ) (z : ℍ) :
    (pairMap t a b z).re = b-t.val^2*(z.re-a)/denom a z ∧
    (pairMap t a b z).im = t.val^2*z.im/denom a z := by
  have eq := pair_coef t a b z
  have sq : Complex.normSq ((z:ℂ)-(a:ℂ))=denom a z := by
    simp [Complex.normSq_apply,denom,pow_two]
  have A:=congrArg Complex.re eq
  have B:=congrArg Complex.im eq
  simp [Complex.div_re,Complex.div_im,sq,←Complex.ofReal_pow] at A B
  exact ⟨by linarith,by linarith⟩

theorem pair_inverse (t : Radius) (a b : ℝ) (z : ℍ) : pairMap t b a (pairMap t a b z)=z := by
  apply UpperHalfPlane.ext
  rw [pair_coef,pair_coef]
  have ne : (z:ℂ)-(a:ℂ)≠0 := by
    intro eq
    have h:=congrArg Complex.im eq
    simp at h
    exact z.im_pos.ne' h
  have tp : (t.val:ℂ)≠0 := by exact_mod_cast t.property.ne'
  field_simp [ne,tp]
  <;> ring

def pairing (t : Radius) (a b : ℝ) : ℍ ≃ᵢ ℍ where
  toFun := pairMap t a b
  invFun := pairMap t b a
  left_inv := pair_inverse t a b
  right_inv := pair_inverse t b a
  isometry_toFun := pairMap_iso t a b

theorem pair_identity (t : Radius) (a b x y : ℝ) :
    2*t.val^2*cosh (dist (pairMap t a b (mark x)) (mark y)) =
      ((b-y)*(x-a)-t.val^2)^2 + (b-y)^2 + (x-a)^2 + 1 := by
  obtain ⟨A,B⟩:=pair_coords t a b (mark x)
  rw [UpperHalfPlane.cosh_dist',A,B]
  change 2*t.val^2*((((b-t.val^2*(x-a)/((x-a)^2+1^2))-y)^2+
    (t.val^2*1/((x-a)^2+1^2))^2+1^2)/(2*(t.val^2*1/((x-a)^2+1^2))*1))=_
  have dp : 0<(x-a)^2+1^2 := by positivity
  field_simp [dp.ne',t.property.ne']
  <;> ring

/-- The image lies close to its exit port whenever the input is far from its entry port. -/
theorem exit_offset {a b : ℝ} (t : Radius) (z : ℍ) (h : t.val^2≤denom a z) :
    |(pairMap t a b z).re-b|≤t.val := by
  rw [(pair_coords t a b z).1,sub_sub_cancel_left,abs_neg,abs_div,abs_mul,
    abs_of_nonneg (sq_nonneg _),abs_of_pos (denom_pos a z),div_le_iff₀ (denom_pos a z)]
  have bd : |z.re-a|^2≤denom a z := by rw [sq_abs];unfold denom; nlinarith [sq_nonneg z.im]
  have step : t.val*|z.re-a|≤denom a z := by nlinarith [sq_nonneg (t.val-|z.re-a|)]
  nlinarith [mul_le_mul_of_nonneg_left step t.property.le]

end InfiniteSchottky

namespace InfiniteSchottky
open Real Finset

abbrev Site (m : ℕ) := Finset (Fin m)
abbrev Edge (m : ℕ) := {si : Site m × Fin m // si.2∈si.1}
abbrev Ends (m : ℕ) := Edge m × Bool
abbrev Atom (m : ℕ) := Fin m ⊕ Site m

def code {α : Type*} [Fintype α] (i : α) : ℕ := (Fintype.equivFin α i).val
theorem code_inj {α : Type*} [Fintype α] : Function.Injective (@code α _) := fun _ _ e=>(Fintype.equivFin α).injective (Fin.ext e)
def xpos {m : ℕ} (i : Fin m) : ℝ := 20*(i.val:ℝ)
def ypos {m : ℕ} (R : ℝ) (S : Site m) : ℝ := 20*(exp R + m + code S + 1)
def atomPos {m : ℕ} (R : ℝ) : Atom m → ℝ := Sum.elim xpos (ypos R)
def endpoint {m : ℕ} (l : Ends m) : Atom m := if l.2 then .inl l.1.val.2 else .inr l.1.val.1
def offset {m : ℕ} (l : Ends m) : ℝ := (code l:ℝ)/((Fintype.card (Ends m):ℝ)+1)
def portPos {m : ℕ} (R : ℝ) (l : Ends m) : ℝ := atomPos R (endpoint l)+offset l
def circleR (R : ℝ) : Radius := ⟨3 / exp (R/2),by positivity⟩

theorem int_gap {i j : ℕ} (ne : i≠j) : 1≤|(i:ℝ)-(j:ℝ)| := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have le : (i:ℝ)+1≤j := by exact_mod_cast lt
    linarith [neg_le_abs ((i:ℝ)-j)]
  · have le : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast gt
    linarith [le_abs_self ((i:ℝ)-j)]

theorem xy_gap {m : ℕ} (R : ℝ) (i : Fin m) (S : Site m) : 20*exp R+20 ≤ ypos R S - xpos i := by
  unfold ypos xpos
  have hi : (i.val:ℝ)≤m := by exact_mod_cast i.isLt.le
  linarith [Nat.cast_nonneg (α:=ℝ) (code S)]

theorem atoms_apart {m : ℕ} (R : ℝ) (i j : Atom m) (ne : i≠j) : 20≤|atomPos R i-atomPos R j| := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have gap:= int_gap (i:=i.val) (j:=j.val) (fun e=>ne (congrArg Sum.inl (Fin.ext e)))
      change 20≤|20*(i.val:ℝ)-20*(j.val:ℝ)|
      rw [←mul_sub,abs_mul];norm_num;linarith
    | inr S =>
      change 20≤|xpos i-ypos R S|
      linarith [xy_gap R i S,exp_pos R,neg_le_abs (xpos i-ypos R S)]
  | inr S =>
    cases j with
    | inl j =>
      change 20≤|ypos R S-xpos j|
      linarith [xy_gap R j S,exp_pos R,le_abs_self (ypos R S-xpos j)]
    | inr T =>
      have gap:= int_gap (i:=code S) (j:=code T) (fun e=>ne (congrArg Sum.inr (code_inj e)))
      change 20≤|20*(exp R+m+(code S:ℝ)+1)-20*(exp R+m+(code T:ℝ)+1)|
      rw [show 20*(exp R+m+(code S:ℝ)+1)-20*(exp R+m+(code T:ℝ)+1)=20*((code S:ℝ)-code T) by ring,
        abs_mul]
      norm_num;linarith

theorem offset_range {m : ℕ} (l : Ends m) : 0≤offset l ∧ offset l≤1 := by
  have h : (code l:ℝ)<Fintype.card (Ends m) := by exact_mod_cast (Fintype.equivFin _ l).isLt
  dsimp [offset];constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)];linarith

theorem offset_ne {m : ℕ} {l k : Ends m} (ne : l≠k) :
    1/((Fintype.card (Ends m):ℝ)+1)≤|offset l-offset k| := by
  have gr:=int_gap (i:=code l) (j:=code k) (fun e=>ne (code_inj e))
  rw [offset,offset,←sub_div,abs_div,abs_of_pos (by positivity : 0<(Fintype.card (Ends m):ℝ)+1)]
  exact div_le_div_of_nonneg_right gr (by positivity)

theorem circle_capacity {m : ℕ} {R : ℝ} (big : 20*((m:ℝ)+1)≤R) :
    6*(circleR R).val ≤ 1/((Fintype.card (Ends m):ℝ)+1) := by
  have size : Fintype.card (Ends m)≤2*(m*2^m) := by
    have edge := Fintype.card_le_of_injective (fun e:Edge m=>e.val) Subtype.val_injective
    simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin] at edge
    simp only [Ends,Fintype.card_prod,Fintype.card_bool]
    nlinarith
  have p : (m:ℝ)≤(2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  have size' : (Fintype.card (Ends m):ℝ)≤2*((m:ℝ)*(2:ℝ)^m) := by exact_mod_cast size
  have sq : (4:ℝ)^m=(2:ℝ)^m*(2:ℝ)^m := by rw [←mul_pow];norm_num
  have sN : (Fintype.card (Ends m):ℝ)+1≤3*(4:ℝ)^m := by
    have one : (1:ℝ)≤(4:ℝ)^m:=one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right p (by positivity : 0≤(2:ℝ)^m),sq]
  have e10 : (60:ℝ)≤exp 10 := by
    have step : (2:ℝ)≤exp 1 := by linarith [Real.exp_one_gt_d9]
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) step 10
    rw [←Real.exp_nat_mul] at pow
    norm_num at pow; linarith
  have B : 18*((Fintype.card (Ends m):ℝ)+1) ≤ exp (R/2) := by
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) (show 4≤exp 10 by linarith) m
    have mul := mul_le_mul pow e10 (by norm_num : (0:ℝ)≤60) (by positivity)
    rw [←Real.exp_nat_mul,←Real.exp_add] at mul
    have lg := Real.exp_le_exp.mpr (show (m:ℝ)*10+10≤R/2 by linarith)
    nlinarith only [mul,sN,lg]
  change 6*(3/exp (R/2))≤_
  rw [le_div_iff₀ (by positivity)]
  calc
    6*(3/exp (R/2))*((Fintype.card (Ends m):ℝ)+1)
        =18*((Fintype.card (Ends m):ℝ)+1)/exp (R/2) := by ring
    _ ≤ 1 := by rw [div_le_one (exp_pos _)];exact B

theorem circle_small {m : ℕ} {R : ℝ} (big : 20*((m:ℝ)+1)≤R) : (circleR R).val≤1/4 := by
  have cap:=circle_capacity big
  have le : 1/((Fintype.card (Ends m):ℝ)+1)≤1 := by
    rw [div_le_one (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Ends m))]
  linarith

theorem ports_apart {m : ℕ} {R : ℝ} (big : 20*((m:ℝ)+1)≤R) (l k : Ends m) (ne : l≠k) :
    6*(circleR R).val ≤ |portPos R l-portPos R k| := by
  by_cases e : endpoint l=endpoint k
  · simpa [portPos,e] using (circle_capacity big).trans (offset_ne ne)
  · have sep:=atoms_apart R _ _ e
    have tri := abs_sub_le (atomPos R (endpoint l)) (portPos R l) (atomPos R (endpoint k))
    have tri' := abs_sub_le (portPos R l) (portPos R k) (atomPos R (endpoint k))
    have off (j : Ends m) : |portPos R j-atomPos R (endpoint j)|≤1 := by
      simpa [portPos,abs_of_nonneg (offset_range j).1] using (offset_range j).2
    rw [abs_sub_comm _ (portPos R l)] at tri
    linarith [off l,off k,circle_small big]

end InfiniteSchottky

namespace InfiniteDeck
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

end InfiniteDeck

namespace InfiniteDeck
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

end InfiniteDeck

namespace InfiniteSchottky
open Real UpperHalfPlane FreeGroup
open scoped UpperHalfPlane
variable {E : Type*}
abbrev Letter (E : Type*) := E×Bool
def flip (l : Letter E) : Letter E := (l.1,!l.2)
structure Ports (E : Type*) where
  radius : Radius
  small : radius.val ≤ 1/4
  port : Letter E→ℝ
  separate (l k : Letter E) : l≠k → 6*radius.val≤|port l-port k|

def gen (P : Ports E) (e : E) := pairing P.radius (P.port (e,true)) (P.port (e,false))
def rho (P : Ports E) : FreeGroup E →* (ℍ ≃ᵢ ℍ) := FreeGroup.lift (gen P)
def deckAction (P : Ports E) : MulAction (FreeGroup E) ℍ where
  smul g z:=rho P g z
  one_smul z:=by change rho P 1 z=z;rw [(rho P).map_one];rfl
  mul_smul g h z:=by change rho P (g*h) z=_;rw [(rho P).map_mul];rfl

theorem letter_apply (P : Ports E) (l : Letter E) (rest : List (Letter E)) (z : ℍ) :
    rho P (mk (l::rest)) z = pairMap P.radius (P.port l) (P.port (flip l)) (rho P (mk rest) z) := by
  rcases l with ⟨e,b⟩;cases b <;> simp [rho,FreeGroup.lift_mk,flip,IsometryEquiv.mul_apply,gen,pairing] <;> rfl

theorem reduced_next {l k : Letter E} {tail : List (Letter E)} (h : IsReduced (l::k::tail)) :
    l≠flip k := by
  have ne:= (isReduced_cons_cons.mp h).1
  rintro rfl
  have eq:=ne rfl
  cases k with | mk e b => cases b <;> contradiction

theorem reduced_decay (P : Ports E) (x : ℝ) (l : Letter E) (rest : List (Letter E))
    (h : IsReduced (l::rest)) :
    let w:=rho P (mk (l::rest)) (mark x)
    |w.re-P.port (flip l)|≤P.radius.val ∧ w.im≤P.radius.val^2*(1/16:ℝ)^rest.length := by
  induction rest generalizing l with
  | nil =>
    rw [letter_apply]
    change |(pairMap _ _ _ (mark x)).re-_|≤_ ∧ (pairMap _ _ _ (mark x)).im≤_*1
    have d : 1≤denom (P.port l) (mark x) := by change 1≤(x-_)^2+1^2;nlinarith [sq_nonneg (x-P.port l)]
    have t:=P.radius.property
    have small:=P.small
    refine ⟨exit_offset _ _ (by nlinarith),?_⟩
    rw [(pair_coords ..).2,mul_one,div_le_iff₀ (denom_pos ..)]
    change P.radius.val^2*1≤_
    nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg P.radius.val)]
  | cons k tail ih =>
    have H:=ih k (isReduced_cons_cons.mp h).2
    let z:=rho P (mk (k::tail)) (mark x)
    change |z.re-P.port (flip k)|≤_ ∧ z.im≤_ at H
    have gap:=P.separate l (flip k) (reduced_next h)
    have tri:=abs_sub_le (P.port l) z.re (P.port (flip k))
    rw [abs_sub_comm (P.port l) z.re] at tri
    have far : 4*P.radius.val≤|z.re-P.port l| := by linarith [H.1,P.radius.property]
    have sq:=sq_le_sq₀ (show 0≤4*P.radius.val by linarith [P.radius.property]) (abs_nonneg (z.re-P.port l))
    have bound:=sq.mpr far
    rw [sq_abs] at bound
    have d : 16*P.radius.val^2≤denom (P.port l) z := by unfold denom;nlinarith [sq_nonneg z.im]
    rw [letter_apply]
    change |(pairMap _ _ _ z).re-_|≤_ ∧ (pairMap _ _ _ z).im≤_
    refine ⟨exit_offset _ _ (by nlinarith [sq_nonneg P.radius.val]),?_⟩
    rw [(pair_coords ..).2,List.length_cons,pow_succ]
    have tpos:=sq_pos_of_pos P.radius.property
    have div : P.radius.val^2/(denom (P.port l) z)≤1/16 := by
      rw [div_le_iff₀ (denom_pos ..)];linarith
    calc
      P.radius.val^2*z.im/denom (P.port l) z = z.im*(P.radius.val^2/denom (P.port l) z) := by ring
      _ ≤ (P.radius.val^2*(1/16:ℝ)^tail.length)*(1/16) := mul_le_mul H.2 div (div_nonneg (sq_nonneg _) (denom_pos ..).le) (by positivity)
      _ = _ := by ring

theorem height_length (P : Ports E) [DecidableEq E] (g : FreeGroup E) (x : ℝ) :
    (rho P g (mark x)).im≤(1/4:ℝ)^g.toWord.length := by
  have eq:= @mk_toWord E _ g
  generalize e : g.toWord=w at *
  have red : IsReduced w := e ▸ isReduced_toWord (x:=g)
  cases w with
  | nil => rw [←eq];rfl
  | cons l t =>
    rw [←eq]
    have H:=(reduced_decay P x l t red).2
    simp only [List.length_cons,pow_succ]
    have sm : P.radius.val^2≤1/4 := by nlinarith [P.small,P.radius.property,sq_nonneg (P.radius.val-1/4),mul_nonneg P.radius.property.le (sub_nonneg.mpr P.small)]
    have cmp : (1/16:ℝ)^t.length≤(1/4:ℝ)^t.length := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact H.trans (by simpa [mul_comm] using mul_le_mul sm cmp (by positivity) (by norm_num : (0:ℝ)≤1/4))

theorem power_length [DecidableEq E] {g : FreeGroup E} (ng : g≠1) (n : ℕ) :
    n≤(g^n).toWord.length := by
  cases n with
  | zero => simp
  | succ n =>
    rw [toWord_pow,reduceCyclically.reduce_flatten_replicate_succ isReduced_toWord]
    have ne : reduceCyclically g.toWord≠[] := by
      intro nil
      have eq:=congrArg (mk (α:=E)) (reduceCyclically.conj_conjugator_reduceCyclically g.toWord)
      rw [nil] at eq
      apply ng
      simpa [←FreeGroup.mul_mk,←FreeGroup.inv_mk,FreeGroup.mk_toWord] using eq.symm
    have pos:= List.length_pos_iff.mpr ne
    simp only [List.length_append,List.length_flatten,List.map_replicate,List.sum_replicate,
      smul_eq_mul]
    nlinarith [Nat.mul_le_mul_left (n+1) pos]

theorem displacement_length (P : Ports E) [DecidableEq E] (g : FreeGroup E) (x : ℝ) :
    (g.toWord.length:ℝ)≤dist (mark x) (rho P g (mark x)) := by
  let n:=g.toWord.length
  have h := height_length P g x
  have logh:=log_le_log (rho P g (mark x)).im_pos h
  rw [log_pow,show (1/4:ℝ)=(4:ℝ)⁻¹ by norm_num,log_inv] at logh
  have l4 : 1≤log 4 := by rw [←Real.log_exp 1];apply log_le_log (exp_pos _);linarith [Real.exp_one_lt_d9]
  have hd := UpperHalfPlane.dist_log_im_le (mark x) (rho P g (mark x))
  change dist (log 1) _≤_ at hd
  rw [Real.log_one,Real.dist_eq,zero_sub,abs_neg] at hd
  nlinarith [neg_le_abs (log (rho P g (mark x)).im),mul_le_mul_of_nonneg_right l4 (Nat.cast_nonneg (α:=ℝ) n)]

theorem schottky_thick (P : Ports E) : letI:=deckAction P; InfiniteDeck.ThickAction (FreeGroup E) 1 := by
  classical
  letI:=deckAction P
  have iso (g : FreeGroup E) : Isometry (fun z : ℍ=>g • z) := (rho P g).isometry
  have one (g : FreeGroup E) (ng : g≠1) (z : ℍ) : 1≤dist z (g • z) := by
    by_contra! small
    let o:=mark 0
    obtain ⟨n,hn⟩:=exists_nat_gt (2*dist o z/(1-dist z (g • z)))
    have hpow : ∀ n:ℕ,dist z ((g^n) • z)≤(n:ℝ)*dist z (g • z) := by
      intro k;induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,mul_smul,Nat.cast_succ,add_mul,one_mul]
        exact (dist_triangle _ _ _).trans (add_le_add ih ((iso (g^k)).dist_eq _ _).le)
    have lb : (n:ℝ)≤dist o ((g^n) • o) :=
      (show (n:ℝ)≤((g^n).toWord.length:ℝ) by exact_mod_cast power_length ng n).trans (displacement_length P (g^n) 0)
    have tri:=dist_triangle4 o z ((g^n) • z) ((g^n) • o)
    rw [(iso (g^n)).dist_eq,dist_comm z o] at tri
    have bad:=(div_lt_iff₀ (by linarith : 0<1-dist z (g • z))).mp hn
    nlinarith [hpow n]
  refine ⟨zero_lt_one,iso,?_⟩
  intro z g h ne
  have q := one (g⁻¹*h) (fun e=>ne (inv_mul_eq_one.mp e)) z
  rw [←(iso g).dist_eq z ((g⁻¹*h) • z)] at q
  simpa only [mul_smul,smul_inv_smul] using q
end InfiniteSchottky

namespace InfiniteSchottky
open Real Finset UpperHalfPlane
open scoped UpperHalfPlane

abbrev AllEdge := Σ m:ℕ,Edge m
abbrev AllEnd := AllEdge × Bool
def localEnd (l : AllEnd) : Ends l.1.1 := (l.1.2,l.2)
def fixedR (m : ℕ) : ℝ := 20*((m:ℝ)+1)
def scale (m : ℕ) : Radius := ⟨(1/4)/(circleR (fixedR m)).val,div_pos (by norm_num) (circleR _).property⟩
theorem scale_radius (m : ℕ) : (scale m).val*(circleR (fixedR m)).val=1/4 := by
  change (1/4)/(circleR (fixedR m)).val*(circleR (fixedR m)).val=_
  exact div_mul_cancel₀ _ (circleR _).property.ne'
theorem scale_one (m : ℕ) : 1≤(scale m).val := by
  change 1≤(1/4)/(circleR (fixedR m)).val
  rw [le_div_iff₀ (circleR _).property,one_mul];exact circle_small (m:=m) le_rfl

def blockWidth (m : ℕ) : ℝ := 20*(exp (fixedR m) + m + (2:ℝ)^m + 3)
theorem atom_range {m : ℕ} (a : Atom m) :
    0≤atomPos (fixedR m) a ∧ atomPos (fixedR m) a+1≤blockWidth m := by
  cases a with
  | inl i =>
    change 0≤20*(i.val:ℝ) ∧ 20*(i.val:ℝ)+1≤_
    have hi : (i.val:ℝ)≤m := by exact_mod_cast i.isLt.le
    dsimp [blockWidth];constructor
    · positivity
    · linarith [exp_pos (fixedR m),pow_pos (by norm_num : 0<(2:ℝ)) m]
  | inr S =>
    have h := (Fintype.equivFin (Site m) S).isLt
    have size : Fintype.card (Site m)=2^m := by simp [Site]
    have sc : (code S:ℝ)≤(2:ℝ)^m := by exact_mod_cast (show code S≤2^m by rw [←size]; exact h.le)
    change 0≤20*(exp (fixedR m)+m+(code S:ℝ)+1) ∧ _≤_
    dsimp [blockWidth,ypos,atomPos];constructor
    · positivity
    · linarith

theorem port_range {m : ℕ} (l : Ends m) :
    0≤portPos (fixedR m) l ∧ portPos (fixedR m) l ≤blockWidth m := by
  obtain ⟨A,B⟩:=atom_range (endpoint l)
  obtain ⟨L,U⟩:=offset_range l
  dsimp [portPos];constructor <;>linarith

def leftEdge : ℕ→ℝ
  | 0=>0
  | n+1=>leftEdge n+(scale n).val*(blockWidth n+200)
def anchor (n : ℕ) : ℝ := leftEdge n+100*(scale n).val
def globalPos (n : ℕ) (x : ℝ) := anchor n+(scale n).val*x
def mainPort (l : AllEnd) := globalPos l.1.1 (portPos (fixedR l.1.1) (localEnd l))
theorem left_mono : Monotone leftEdge := by
  apply monotone_nat_of_le_succ
  intro n
  change leftEdge n≤leftEdge n+(scale n).val*(blockWidth n+200)
  have s:=(scale n).property
  apply le_add_of_nonneg_right;dsimp [blockWidth];positivity

theorem ordered_blocks {m n : ℕ} (lt : m<n) {x y : ℝ} (xw : x≤blockWidth m) (yp : 0≤y) :
    100*(scale m).val+100*(scale n).val ≤ globalPos n y-globalPos m x := by
  have le := left_mono (Nat.succ_le_of_lt lt)
  change leftEdge m+(scale m).val*(blockWidth m+200)≤leftEdge n at le
  dsimp [globalPos,anchor]
  nlinarith [mul_le_mul_of_nonneg_left xw (scale m).property.le,mul_nonneg (scale n).property.le yp]

theorem blocks_apart {m n : ℕ} (ne : m≠n) {x y : ℝ}
    (X : 0≤x ∧ x≤blockWidth m) (Y : 0≤y ∧ y≤blockWidth n) :
    100*(scale m).val+100*(scale n).val ≤ |globalPos n y-globalPos m x| := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (ordered_blocks lt X.2 Y.1).trans (le_abs_self _)
  · have a:=ordered_blocks gt Y.2 X.1
    linarith [neg_le_abs (globalPos n y-globalPos m x)]

def globalRadius : Radius := ⟨1/4,by norm_num⟩
theorem mainPort_sep (l k : AllEnd) (ne : l≠k) : 6*globalRadius.val≤|mainPort l-mainPort k| := by
  rcases l with ⟨⟨m,e⟩,b⟩
  rcases k with ⟨⟨n,f⟩,c⟩
  by_cases eq : m=n
  · subst n
    have lt : (e,b)≠(f,c) := by rintro h;cases h;exact ne rfl
    have gap:=ports_apart (m:=m) (R:=fixedR m) le_rfl (e,b) (f,c) lt
    change 6*(1/4:ℝ)≤|(anchor m+(scale m).val*portPos _ (e,b))-(anchor m+(scale m).val*portPos _ (f,c))|
    rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos (scale m).property]
    nlinarith [mul_le_mul_of_nonneg_left gap (scale m).property.le,scale_radius m]
  · have gap:=blocks_apart (Ne.symm eq) (port_range (f,c)) (port_range (e,b))
    change 6*(1/4:ℝ)≤|globalPos m (portPos (fixedR m) (e,b))-globalPos n (portPos (fixedR n) (f,c))|
    linarith [scale_one m,scale_one n]

def globalPorts : Ports AllEdge where
  radius:=globalRadius
  small:=le_rfl
  port:=mainPort
  separate:=mainPort_sep

def chartPort (m : ℕ) (l : AllEnd) := (mainPort l-anchor m)/(scale m).val
theorem chart_formula (m : ℕ) (l : AllEnd) : mainPort l=anchor m+(scale m).val*chartPort m l := by
  dsimp [chartPort];field_simp [(scale m).property.ne'];ring
theorem chart_same (m : ℕ) (e : Edge m) (b : Bool) :
    chartPort m (⟨m,e⟩,b) = portPos (fixedR m) (e,b) := by
  change (anchor m+(scale m).val*portPos _ (e,b)-anchor m)/(scale m).val=_
  field_simp [(scale m).property.ne'];ring

def chartLayout (m : ℕ) : Ports AllEdge where
  radius:=circleR (fixedR m)
  small:=circle_small (m:=m) le_rfl
  port:=chartPort m
  separate:=by
    intro l k ne
    have gt:=mainPort_sep l k ne
    rw [chart_formula m l,chart_formula m k,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos (scale m).property] at gt
    change 6*(1/4:ℝ) ≤ _ at gt
    rw [←scale_radius m] at gt
    exact le_of_mul_le_mul_left (show (scale m).val*(6*(circleR (fixedR m)).val)≤_ by linarith) (scale m).property

theorem chart_other (m : ℕ) (l : AllEnd) (ne : l.1.1≠m) (a : Atom m) :
    19≤|chartPort m l-atomPos (fixedR m) a| := by
  have ar:=atom_range a
  have gap:=blocks_apart (Ne.symm ne) (x:=atomPos (fixedR m) a) (y:=portPos (fixedR l.1.1) (localEnd l))
    ⟨ar.1,by linarith [ar.2]⟩ (port_range (localEnd l))
  change _ ≤ |mainPort l-(anchor m+(scale m).val*atomPos (fixedR m) a)| at gap
  rw [chart_formula m l,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos (scale m).property] at gap
  exact le_of_mul_le_mul_left (show (scale m).val*19≤_ by nlinarith [(scale l.1.1).property,(scale m).property]) (scale m).property

end InfiniteSchottky

namespace InfiniteSchottky
open Real UpperHalfPlane FreeGroup
open scoped UpperHalfPlane

def affine (s : Radius) (h : ℝ) (z : ℍ) : ℍ := h +ᵥ (s • z)
theorem affine_iso (s : Radius) (h : ℝ) : Isometry (affine s h) :=
  (isometry_real_vadd _).comp (isometry_pos_mul _)
theorem affine_coef (s : Radius) (h : ℝ) (z : ℍ) :
    (affine s h z : ℂ)=(h:ℂ)+(s.val:ℂ)*(z:ℂ) := by
  simp [affine,UpperHalfPlane.coe_vadd,UpperHalfPlane.coe_pos_real_smul,Complex.real_smul,add_comm]

theorem affine_pair (t u s : Radius) (h a b : ℝ) (rad : u.val=s.val*t.val) (z : ℍ) :
    affine s h (pairMap t a b z) = pairMap u (h+s.val*a) (h+s.val*b) (affine s h z) := by
  apply UpperHalfPlane.ext
  rw [affine_coef,pair_coef,pair_coef,affine_coef]
  push_cast
  have nz : (z:ℂ)-(a:ℂ)≠0 := by
    intro eq
    exact z.im_pos.ne' (by simpa using congrArg Complex.im eq)
  have sn : (s.val:ℂ)≠0 := by exact_mod_cast s.property.ne'
  have d : (h:ℂ)+s.val*(z:ℂ)-((h:ℂ)+s.val*(a:ℂ))=(s.val:ℂ)*((z:ℂ)-(a:ℂ)) := by ring
  rw [d,rad];push_cast
  field_simp [nz,sn]
  <;>ring

theorem affine_word {E : Type*} (P Q : Ports E) (s : Radius) (h : ℝ)
    (rad : Q.radius.val=s.val*P.radius.val) (ports : ∀ l,Q.port l=h+s.val*P.port l)
    (g : FreeGroup E) (z : ℍ) :
    affine s h (rho P g z) = rho Q g (affine s h z) := by
  classical
  rw [←g.mk_toWord]
  generalize g.toWord=w
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [letter_apply,letter_apply,ports,ports,←ih]
    exact affine_pair _ _ _ _ _ _ rad _

end InfiniteSchottky

namespace InfiniteSchottky
open Real UpperHalfPlane Finset FreeGroup
open scoped UpperHalfPlane

theorem radius_square (R : ℝ) : (circleR R).val^2*exp R=9 := by
  have eq : exp R=(exp (R/2))^2 := by rw [pow_two,←Real.exp_add];congr 1;ring
  change (3/exp (R/2))^2*exp R=9
  rw [eq];field_simp;norm_num

theorem radius_threshold {R : ℝ} (nonneg : 0≤R) :
    9≤2*(circleR R).val^2*cosh R ∧ 2*(circleR R).val^2*cosh R≤18 := by
  have h:=radius_square R
  have small := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -R≤R by linarith)) (sq_nonneg (circleR R).val)
  rw [Real.cosh_eq]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg (circleR R).val) (exp_pos (-R)).le]

theorem low_far {R y : ℝ} {z : ℍ} (lo : z.im≤(circleR R).val^2/16) : R<dist z (mark y) := by
  by_contra! no
  have hi:=UpperHalfPlane.im_le_im_mul_exp_dist (mark y) z
  rw [dist_comm] at hi
  change 1≤z.im*exp (dist z (mark y)) at hi
  have step := mul_le_mul lo (exp_le_exp.mpr no) (exp_pos _).le (by positivity)
  nlinarith [radius_square R]

theorem near_letter {R a b x y : ℝ} (rp : 0≤R) (sm : (circleR R).val≤1/4)
    (inpt : |x-a|≤1) (out : |b-y|≤1) :
    dist (pairMap (circleR R) a b (mark x)) (mark y)<R := by
  let t:=(circleR R).val
  have tp : 0<t := (circleR R).property
  have t1 : t^2≤1 := by nlinarith [mul_nonneg tp.le (sub_nonneg.mpr (show t≤1 by linarith))]
  have prod : |(b-y)*(x-a)|≤1 := by rw [abs_mul];simpa using mul_le_mul out inpt (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have one : |(b-y)*(x-a)-t^2|≤2 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg t)];linarith)
  have B : ((b-y)*(x-a)-t^2)^2 ≤ 4 := by have h:=(sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mpr one; rw [sq_abs] at h;norm_num at h;exact h
  have X : (x-a)^2≤1 := by simpa using (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr inpt
  have Y : (b-y)^2≤1 := by simpa using (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr out
  have d:=pair_identity (circleR R) a b x y
  have c:=(radius_threshold rp).1
  apply Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg rp |>.mp
  by_contra! no
  have hi:=mul_le_mul_of_nonneg_left no (show 0≤2*t^2 by positivity)
  change 2*t^2*cosh _=_ at d
  change 9≤2*t^2*cosh _ at c
  linarith

theorem far_letter {R a b x y : ℝ} (rp : 0≤R) (far : 19≤|x-a| ∨ 19≤|b-y|) :
    R<dist (pairMap (circleR R) a b (mark x)) (mark y) := by
  have d:=pair_identity (circleR R) a b x y
  have c:=(radius_threshold rp).2
  apply Real.cosh_strictMonoOn.lt_iff_lt rp dist_nonneg |>.mp
  by_contra! no
  have hi:=mul_le_mul_of_nonneg_left no (show 0≤2*(circleR R).val^2 by positivity)
  rcases far with f|f
  · have sq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤19) (abs_nonneg _)).mpr f
    rw [sq_abs] at sq
    nlinarith [sq_nonneg ((b-y)*(x-a)-(circleR R).val^2),sq_nonneg (b-y)]
  · have sq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤19) (abs_nonneg _)).mpr f
    rw [sq_abs] at sq
    nlinarith [sq_nonneg ((b-y)*(x-a)-(circleR R).val^2),sq_nonneg (x-a)]

theorem no_letter {m : ℕ} (R : ℝ) (i : Fin m) (S : Site m) :
    R<dist (mark (xpos i)) (mark (ypos R S)) := by
  have d:=UpperHalfPlane.dist_coe_le (mark (xpos i)) (mark (ypos R S))
  rw [Complex.dist_eq] at d
  have horiz := Complex.abs_re_le_norm (((mark (xpos i)):ℂ)-(mark (ypos R S):ℂ))
  change |xpos i-ypos R S|≤_ at horiz
  change _ ≤ 1*(exp (dist (mark (xpos i)) (mark (ypos R S)))-1) at d
  by_contra! no
  have h:=exp_le_exp.mpr no
  linarith [xy_gap R i S,exp_pos R,neg_le_abs (xpos i-ypos R S)]

theorem port_track {m : ℕ} (R : ℝ) (k : Ends m) :
    |portPos R k-atomPos R (endpoint k)|≤1 := by
  simpa [portPos,abs_of_nonneg (offset_range k).1] using (offset_range k).2

theorem wrong_port {m : ℕ} (R : ℝ) (k : Ends m) (a : Atom m) (ne : endpoint k≠a) :
    19≤|portPos R k-atomPos R a| := by
  have sep:=atoms_apart R _ _ ne
  have tri:=abs_sub_le (atomPos R (endpoint k)) (portPos R k) (atomPos R a)
  rw [abs_sub_comm _ (portPos R k)] at tri
  linarith [port_track R k]

theorem wrong_letter {m : ℕ} (i : Fin m) (S : Site m) (bad : i∉S) (l : Ends m) :
    endpoint l≠Sum.inl i ∨ endpoint (flip l)≠Sum.inr S := by
  by_contra! h
  rcases l with ⟨⟨⟨T,j⟩,hj⟩,b⟩
  cases b <;> simp [endpoint,flip] at h
  obtain ⟨rfl,rfl⟩:=h
  exact bad hj

end InfiniteSchottky

namespace InfiniteDeck
open Metric Set UpperHalfPlane
open scoped UpperHalfPlane
variable {G : Type*} [Group G] [MulAction G ℍ] {δ : ℝ}

/-- Projection onto the deck quotient sends every upstairs closed ball onto the corresponding
downstairs closed ball. In particular the quotient is proper and complete. -/
theorem project_balls (h : ThickAction G δ) : letI:=quotientMetric h
    ∀ a : ℍ,∀ r : ℝ,projectDeck G '' closedBall a r=closedBall (projectDeck G a) r := by
  letI:=quotientMetric h
  intro a r
  ext q;constructor
  · rintro ⟨z,hz,rfl⟩
    change orbitD G (projectDeck G z).out (projectDeck G a).out≤r
    change quotientD G (projectDeck G z) (projectDeck G a)≤r
    rw [deck_project h]
    exact (deck_le _ _ _ 1).trans (by simpa using hz)
  · intro hq
    obtain ⟨g,min⟩:=deck_min h q.out a
    have rep: projectDeck G q.out=q:=q.out_eq
    refine ⟨g • q.out,?_,(move_rep ..).trans rep⟩
    change dist (g • q.out) a≤r
    rw [←min,rep_distance h rep rfl]
    exact hq

theorem deck_proper (h : ThickAction G δ) : letI:=quotientMetric h; ProperSpace (DeckQuotient G) := by
  letI:=quotientMetric h
  have lip : LipschitzWith 1 (projectDeck G) := LipschitzWith.of_dist_le_mul fun x y=>by
    change quotientD G (projectDeck G x) (projectDeck G y)≤_
    rw [deck_project h]
    simpa using deck_le G x y 1
  refine ⟨fun q r=>?_⟩
  have eq:=project_balls h q.out r
  have out : projectDeck G q.out=q := q.out_eq
  rw [out] at eq
  rw [←eq]
  exact @IsCompact.image _ _ _ ((quotientMetric h).toUniformSpace.toTopologicalSpace) _ _ (isCompact_closedBall q.out r) lip.continuous

/-- On a uniformly sized neighborhood projection preserves every pairwise distance, so
the metric quotient is locally the ordinary curvature-minus-one hyperbolic plane. -/
theorem project_local (h : ThickAction G δ) (a : ℍ) (z w : ℍ)
    (hz : dist z a<δ/4) (hw : dist w a<δ/4) :
    quotientD G (projectDeck G z) (projectDeck G w)=dist z w := by
  rw [deck_project h]
  refine le_antisymm (by simpa using deck_le G z w 1) ?_
  obtain ⟨g,min⟩:=deck_min h z w
  rw [min]
  by_cases eq : g=1
  · simp [eq]
  · have sep:=h.separate a 1 g (Ne.symm eq)
    rw [one_smul] at sep
    have tri := dist_triangle4 a w (g • z) (g • a)
    rw [(h.iso g).dist_eq,dist_comm w (g • z),dist_comm a w] at tri
    linarith [dist_triangle z a w,dist_comm a w]

end InfiniteDeck

namespace InfiniteSchottky
open Real Finset Metric Set UpperHalfPlane FreeGroup InfiniteDeck
open scoped UpperHalfPlane

theorem local_nonmember (m : ℕ) (S : Site m) (i : Fin m) (bad : i∉S) (g : FreeGroup AllEdge) :
    fixedR m<dist (rho (chartLayout m) g (mark (xpos i))) (mark (ypos (fixedR m) S)) := by
  classical
  have rp : 0≤fixedR m := by dsimp [fixedR];positivity
  have eq:= @mk_toWord AllEdge _ g
  generalize word_eq : g.toWord=w at *
  have red : IsReduced w:=word_eq ▸ isReduced_toWord (x:=g)
  rw [←eq]
  cases w with
  | nil => exact no_letter _ i S
  | cons l tail =>
    cases tail with
    | nil =>
      rw [letter_apply]
      apply far_letter rp
      rcases l with ⟨⟨n,e⟩,b⟩
      by_cases eq : n=m
      · subst n
        change 19≤|xpos i-chartPort m (⟨m,e⟩,b)| ∨
          19≤|chartPort m (⟨m,e⟩,!b)-ypos (fixedR m) S|
        rw [chart_same,chart_same]
        rcases wrong_letter i S bad (e,b) with no|no
        · left;rw [abs_sub_comm];exact wrong_port _ _ (.inl i) no
        · right;exact wrong_port _ (flip (e,b)) (.inr S) no
      · left;rw [abs_sub_comm];exact chart_other m (⟨n,e⟩,b) eq (.inl i)
    | cons k rest =>
      have d:=(reduced_decay (chartLayout m) (xpos i) l (k::rest) red).2
      apply low_far
      change _≤(circleR (fixedR m)).val^2*(1/16:ℝ)^(rest.length+1) at d
      have one : (1/16:ℝ)^rest.length≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [pow_succ (1/16:ℝ)] at d
      nlinarith [mul_le_mul_of_nonneg_left one (sq_nonneg (circleR (fixedR m)).val)]

theorem local_member (m : ℕ) (S : Site m) (i : Fin m) (good : i∈S) :
    ∃ g : FreeGroup AllEdge,dist (rho (chartLayout m) g (mark (xpos i))) (mark (ypos (fixedR m) S))<fixedR m := by
  let e : Edge m:=⟨(S,i),good⟩
  let l : AllEnd:=(⟨m,e⟩,true)
  refine ⟨mk [l],?_⟩
  rw [letter_apply]
  apply near_letter (R:=fixedR m) (by dsimp [fixedR];positivity) (circle_small (m:=m) le_rfl)
  · change |xpos i-chartPort m (⟨m,e⟩,true)|≤1
    rw [chart_same,abs_sub_comm];exact port_track _ (e,true)
  · change |chartPort m (⟨m,e⟩,false)-ypos (fixedR m) S|≤1
    rw [chart_same];exact port_track _ (e,false)

theorem block_distance (m : ℕ) (g : FreeGroup AllEdge) (z w : ℍ) :
    dist (rho globalPorts g (affine (scale m) (anchor m) z)) (affine (scale m) (anchor m) w) =
    dist (rho (chartLayout m) g z) w := by
  rw [←affine_word (chartLayout m) globalPorts (scale m) (anchor m) (scale_radius m).symm (chart_formula m), (affine_iso (scale m) (anchor m)).dist_eq]

/-- One proper complete curvature-minus-one surface, with a common local hyperbolic
chart radius, strictly realizes every finite size of ball shattering. For each probe set
all witnesses can use one and the same radius. -/
theorem infinite_ball_capacity :
    ∃ X : Type,∃ M : MetricSpace X, letI:=M; ProperSpace X ∧
      CompleteSpace X ∧
      ∃ cover : ℍ→X, Function.Surjective cover ∧
      (∀ a : ℍ,∀ r : ℝ,cover '' closedBall a r=closedBall (cover a) r) ∧
      (∀ a z w : ℍ,dist z a<1/4 → dist w a<1/4 → dist (cover z) (cover w)=dist z w) ∧
      ∀ m : ℕ,∃ R : ℝ,0<R ∧ ∃ p : Fin m→X,∀ S : Site m,∃ q : X,∀ i,
        (i∈S → dist (p i) q<R) ∧ (i∉S → R<dist (p i) q) := by
  let G:=FreeGroup AllEdge
  letI:=deckAction globalPorts
  have thick : ThickAction G 1 := schottky_thick globalPorts
  letI:=quotientMetric thick
  letI:=deck_proper thick
  refine ⟨DeckQuotient G,quotientMetric thick,deck_proper thick,inferInstance,projectDeck G,
    fun q=>⟨q.out,q.out_eq⟩,project_balls thick,project_local thick,?_⟩
  intro m
  let A:=affine (scale m) (anchor m)
  refine ⟨fixedR m,by dsimp [fixedR];positivity,fun i=>projectDeck G (A (mark (xpos i))),?_⟩
  intro S
  refine ⟨projectDeck G (A (mark (ypos (fixedR m) S))),fun i=>?_⟩
  change (i∈S → quotientD G _ _<_) ∧ (i∉S → _<quotientD G _ _)
  rw [deck_project thick]
  constructor
  · intro good
    obtain ⟨g,hg⟩:=local_member m S i good
    apply (deck_le G _ _ g).trans_lt
    exact (block_distance m g _ _).trans_lt hg
  · intro bad
    obtain ⟨g,hg⟩:=deck_min thick (A (mark (xpos i))) (A (mark (ypos (fixedR m) S)))
    rw [hg]
    exact (local_nonmember m S i bad g).trans_eq (block_distance m g _ _).symm

end InfiniteSchottky
