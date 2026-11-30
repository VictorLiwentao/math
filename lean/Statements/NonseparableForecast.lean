module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace NonseparableForecast
open Set
open scoped ContDiff

abbrev Point := ℝ × ℝ

def reports : Set Point := Ioo 0 (1/4 : ℝ) ×ˢ Ioo 0 (1/4 : ℝ)

def laws : Set Point := {p | 0 < p.2 ∧ p.2 < 1/4 ∧ 0 < p.1 ∧ p.1 < 1/4 + p.2/16}

def law (q : Point) : Point := (q.1 + q.2*q.1^2, q.2)
def truth (p : Point) : Point := (2*p.1/(1+Real.sqrt (1+4*p.1*p.2)),p.2)

theorem law_mem (q : Point) (hq : q∈reports) : law q ∈ laws := by
  obtain ⟨⟨hr,hr'⟩,hs,hs'⟩ := hq
  refine ⟨hs,hs',add_pos_of_pos_of_nonneg hr (mul_nonneg hs.le (sq_nonneg _)),?_⟩
  change q.1+q.2*q.1^2 < 1/4 + q.2/16
  have : q.1^2 < (1/4 : ℝ)^2 := sq_lt_sq' (by linarith) hr'
  nlinarith [mul_lt_mul_of_pos_left this hs]

theorem prob_law (p : Point) (hp : p∈laws) : 0 < p.1 ∧ 0 < p.2 ∧ 0 < 1-p.1-p.2 := by
  obtain ⟨hy,hy',hx,hx'⟩ := hp
  exact ⟨hx,hy,by linarith⟩

theorem truth_law (q : Point) (hq : q∈reports) : truth (law q) = q := by
  obtain ⟨⟨hr,hr'⟩,hs,hs'⟩ := hq
  refine Prod.ext ?_ rfl
  change 2*(q.1+q.2*q.1^2)/(1+Real.sqrt (1+4*(q.1+q.2*q.1^2)*q.2))=q.1
  rw [show 1+4*(q.1+q.2*q.1^2)*q.2=(1+2*q.1*q.2)^2 by ring,
    Real.sqrt_sq (by positivity)]
  apply (div_eq_iff (by positivity)).2
  ring

theorem law_truth (p : Point) (hp : p∈laws) : truth p ∈ reports ∧ law (truth p)=p := by
  obtain ⟨hy,hy',hx,hx'⟩ := hp
  let z := Real.sqrt (1+4*p.1*p.2)
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have zs : z^2=1+4*p.1*p.2 := Real.sq_sqrt (by positivity)
  have den : 0 < 1+z := by positivity
  let r := 2*p.1/(1+z)
  have hr : 0<r := div_pos (by positivity) den
  have fact : r+p.2*r^2=p.1 := by
    dsimp [r]; field_simp
    nlinarith only [zs,congrArg (fun t : ℝ => p.1*t) zs]
  have small : r<1/4 := by
    by_contra! h
    have sq := mul_le_mul h h (by norm_num) hr.le
    nlinarith [mul_le_mul_of_nonneg_left sq hy.le]
  exact ⟨⟨⟨hr,small⟩,hy,hy'⟩,Prod.ext fact rfl⟩

theorem smooth_domains : Convex ℝ reports ∧ Convex ℝ laws ∧ IsOpen reports ∧ IsOpen laws ∧
    ContDiff ℝ ∞ law ∧ ContDiffOn ℝ ∞ truth laws := by
  refine ⟨(convex_Ioo _ _).prod (convex_Ioo _ _),?_,isOpen_Ioo.prod isOpen_Ioo,?_,?_,?_⟩
  · rintro p ⟨hy,hy',hx,hx'⟩ q ⟨ky,ky',kx,kx'⟩ a b ha hb hab
    have pos {u v : ℝ} (hu : 0<u) (hv : 0<v) : 0<a*u+b*v := by
      rcases ha.eq_or_lt with e | e
      · rw [←e,zero_mul,zero_add]; apply mul_pos _ hv; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos e hu) (mul_nonneg hb hv.le)
    change 0<a*p.2+b*q.2 ∧ a*p.2+b*q.2<1/4 ∧ 0<a*p.1+b*q.1 ∧
      a*p.1+b*q.1<1/4+(a*p.2+b*q.2)/16
    exact ⟨pos hy ky,by nlinarith [pos (sub_pos.mpr hy') (sub_pos.mpr ky')],pos hx kx,
      by nlinarith [pos (sub_pos.mpr hx') (sub_pos.mpr kx')]⟩
  · exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst (continuous_const.add (continuous_snd.div_const 16)))))
  · unfold law; fun_prop
  · intro p hp
    obtain ⟨hy,-,hx,-⟩ := hp
    have sqp : 0 < 1+4*p.1*p.2 := by positivity
    have den : 0 < 1+Real.sqrt (1+4*p.1*p.2) := by positivity
    unfold truth
    fun_prop (disch := first | exact sqp.ne' | exact den.ne')

/-- Outcomes 1, 2 and 3 have indicator pairs (1,0), (0,1) and (0,0). -/
def mean (p : Point) (f : Point → ℝ) :=
  p.1 * f (1,0) + p.2 * f (0,1) + (1-p.1-p.2) * f (0,0)

def firstScore (t : ℝ) (z : Point) := t*z.1-t^2/2-t^3*z.2/3
def secondScore (t : ℝ) (z : Point) := 2*t*z.2-t^2
def jointScore (q z : Point) :=
  2*((law q).1*z.1+(law q).2*z.2)-((law q).1^2+(law q).2^2)

theorem proper_scores (p : Point) (hp : p∈laws) :
    (∀ t ∈ Ioo 0 (1/4 : ℝ), t≠(truth p).1 →
      mean p (firstScore t)<mean p (firstScore (truth p).1)) ∧
    (∀ t : ℝ, t≠(truth p).2 → mean p (secondScore t)<mean p (secondScore (truth p).2)) ∧
    (∀ q∈reports, q≠truth p → mean p (jointScore q)<mean p (jointScore (truth p))) := by
  obtain ⟨ht,heq⟩ := law_truth p hp
  let r := (truth p).1
  let s := (truth p).2
  have hx : r+s*r^2=p.1 := congrArg Prod.fst heq
  have hy : s=p.2 := rfl
  have hr : 0<r := ht.1.1
  have hs : 0<s := ht.2.1
  refine ⟨?_,?_,?_⟩
  · intro t h neq
    have eq : mean p (firstScore r) - mean p (firstScore t) =
        (r-t)^2*(1/2+s*(2*r+t)/3) := by
      simp only [mean, firstScore]
      rw [←hx,←hy]; ring
    have nz : r-t ≠ 0 := sub_ne_zero.mpr (Ne.symm neq)
    have pos := h.1
    exact sub_pos.mp (eq ▸ mul_pos (sq_pos_of_ne_zero nz) (by positivity))
  · intro t neq
    have eq : mean p (secondScore s) - mean p (secondScore t) = (s-t)^2 := by
      simp only [mean,secondScore]; rw [←hy]; ring
    exact sub_pos.mp (eq ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm neq)))
  · intro q hq neq
    let z := law q
    have diff : z ≠ p := by
      intro eq
      exact neq ((truth_law q hq).symm.trans (congrArg truth eq))
    have reg : mean p (jointScore (truth p)) - mean p (jointScore q) =
        (p.1-z.1)^2+(p.2-z.2)^2 := by
      simp only [mean,jointScore,heq,z]; ring
    apply sub_pos.mp
    rw [reg]
    by_cases eq : p.1 = z.1
    · have ne : p.2 ≠ z.2 := fun e => diff (Prod.ext eq.symm e.symm)
      positivity [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · positivity [sq_pos_of_ne_zero (sub_ne_zero.mpr eq)]


/-- An additively separable representation on any open set would cancel across
the corners of a rectangle. The score's rectangular increment is strictly negative. -/
theorem nowhere_separable (U : Set Point) (openU : IsOpen U) (inh : U.Nonempty)
    (sub : U ⊆ reports) : ¬∃ f g : ℝ → ℝ, ∀ q∈U, jointScore q (0,0)=f q.1+g q.2 := by
  rintro ⟨f,g,h⟩
  obtain ⟨⟨a,c⟩,h0⟩ := inh
  obtain ⟨V,hV,W,hW,vw⟩ := mem_nhds_prod_iff.mp (openU.mem_nhds h0)
  obtain ⟨l,u,⟨al,au⟩,boxV⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨m,v,⟨cm,cv⟩,boxW⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  obtain ⟨b,ab,bu⟩ := exists_between au
  obtain ⟨d,cd,dv⟩ := exists_between cv
  have A := boxV (show a∈Ioo l u from ⟨al,au⟩)
  have B := boxV (show b∈Ioo l u from ⟨al.trans ab,bu⟩)
  have C := boxW (show c∈Ioo m v from ⟨cm,cv⟩)
  have D := boxW (show d∈Ioo m v from ⟨cm.trans cd,dv⟩)
  have f00 := h (a,c) (vw ⟨A,C⟩)
  have f10 := h (b,c) (vw ⟨B,C⟩)
  have f01 := h (a,d) (vw ⟨A,D⟩)
  have f11 := h (b,d) (vw ⟨B,D⟩)
  have ha := (sub h0).1.1
  have hc := (sub h0).2.1
  change 0<a at ha
  change 0<c at hc
  have sqd := sq_lt_sq' (by linarith) cd
  have cube : a^3 < b^3 := pow_lt_pow_left₀ ab ha.le (by decide)
  have quart : a^4 < b^4 := pow_lt_pow_left₀ ab ha.le (by decide)
  simp only [jointScore,law, mul_zero,add_zero,sub_zero] at f00 f10 f01 f11
  nlinarith only [f00,f01,f10,f11,mul_pos (sub_pos.mpr cd) (sub_pos.mpr cube),
    mul_pos (sub_pos.mpr sqd) (sub_pos.mpr quart)]

/-- Each real-valued expectation on a three-outcome law has this form in its
first two probabilities. -/
def affineForm (a b c : ℝ) (p : Point) := a*p.1+b*p.2+c

theorem mean_affine (f : Point → ℝ) (p : Point) :
    mean p f=affineForm (f (1,0)-f (0,0)) (f (0,1)-f (0,0)) (f (0,0)) p := by
  unfold mean affineForm; ring

/-- No invertible scalar link of a ratio of expectations can equal the first
forecast coordinate throughout the given open convex law domain. -/
theorem no_ratio (A B : Point → ℝ) (link : ℝ → ℝ) (inj : Function.Injective link)
    (positive : ∀ p∈laws, mean p B ≠ 0) :
    ¬∀ p∈laws, link (mean p A / mean p B) = (truth p).1 := by
  intro h
  let a := A (1,0)-A (0,0)
  let b := A (0,1)-A (0,0)
  let c := A (0,0)
  let d := B (1,0)-B (0,0)
  let e := B (0,1)-B (0,0)
  let f := B (0,0)
  let ratio (r s : ℝ) := (a*(r+s*r^2)+b*s+c)/(d*(r+s*r^2)+e*s+f)
  have den {r s : ℝ} (hr : r∈Ioo 0 (1/4:ℝ)) (hs : s∈Ioo 0 (1/4:ℝ)) :
      d*(r+s*r^2)+e*s+f ≠ 0 := by
    have H := positive (law (r,s)) (law_mem _ ⟨hr,hs⟩)
    rw [mean_affine] at H
    exact H
  have recover {r s : ℝ} (hr : r∈Ioo 0 (1/4:ℝ)) (hs : s∈Ioo 0 (1/4:ℝ)) :
      link (ratio r s)=r := by
    have H := h (law (r,s)) (law_mem _ ⟨hr,hs⟩)
    rw [truth_law _ ⟨hr,hs⟩,mean_affine A,mean_affine B] at H
    exact H
  have in1 : (1/16:ℝ)∈Ioo 0 (1/4:ℝ) := ⟨by norm_num,by norm_num⟩
  have in2 : (1/8:ℝ)∈Ioo 0 (1/4:ℝ) := ⟨by norm_num,by norm_num⟩
  have in3 : (3/16:ℝ)∈Ioo 0 (1/4:ℝ) := ⟨by norm_num,by norm_num⟩
  have poly {r : ℝ} (hr : r∈Ioo 0 (1/4:ℝ)) :
      (c*d-a*f)*r^2+(a*e-b*d)*r+(c*e-b*f)=0 := by
    have eq := inj ((recover hr in1).trans (recover hr in2).symm)
    change _ / _ = _ / _ at eq
    have cross := (div_eq_div_iff (den hr in1) (den hr in2)).mp eq
    linarith [show (c*d-a*f)*r^2+(a*e-b*d)*r+(c*e-b*f) = 16 *
      ((a*(r+1/16*r^2)+b*(1/16)+c)*(d*(r+1/8*r^2)+e*(1/8)+f) -
       (a*(r+1/8*r^2)+b*(1/8)+c)*(d*(r+1/16*r^2)+e*(1/16)+f)) by ring]
  have p1 := poly in1
  have p2 := poly in2
  have p3 := poly in3
  have l1 : c*d-a*f=0 := by linarith
  have l2 : a*e-b*d=0 := by linarith
  have l3 : c*e-b*f=0 := by linarith
  have eqratio : ratio (1/16) (1/16)=ratio (1/8) (1/16) := by
    apply (div_eq_div_iff (den in1 in1) (den in2 in1)).mpr
    linarith
  have bad := (recover in1 in1).symm.trans ((congrArg link eqratio).trans (recover in2 in1))
  norm_num at bad

theorem smooth_scores (z : Point) : ContDiff ℝ ∞ (fun t => firstScore t z) ∧
    ContDiff ℝ ∞ (fun t => secondScore t z) ∧ ContDiff ℝ ∞ (fun q => jointScore q z) := by
  unfold firstScore secondScore jointScore law
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

end NonseparableForecast
