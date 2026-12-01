module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
noncomputable section

section
namespace FragmentLine
open scoped List

/-- The contribution of a gap of length s, equivalently tanh (s/2). -/
def gap (s : ℝ) := (1 - Real.exp (-s)) / (1 + Real.exp (-s))

theorem gap_pos {s : ℝ} (h : 0 < s) : 0 < gap s := by
  apply div_pos _ (by positivity)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

end FragmentLine
end

section
namespace FragmentLine

def kernel (x y : ℝ) := Real.exp (-|x-y|)

theorem kernel_swap (x y : ℝ) : kernel x y = kernel y x := by simp [kernel,abs_sub_comm]

@[simp] theorem kernel_self (x : ℝ) : kernel x x = 1 := by simp [kernel]

theorem kernel_chain {a b x : ℝ} (ab : a ≤ b) (bx : b ≤ x) :
    kernel a x = Real.exp (-(b-a)) * kernel b x := by
  rw [kernel,kernel,abs_of_nonpos (by linarith : a-x ≤ 0),abs_of_nonpos (by linarith : b-x ≤ 0),
    ←Real.exp_add]
  congr 1
  ring

end FragmentLine
end

section
namespace FragmentLine

def linearSum (w : ℝ → ℝ) (l : List ℝ) (f : ℝ → ℝ) : ℝ := (l.map (fun x => w x * f x)).sum

theorem sum_add_scaled (w f g : ℝ → ℝ) (l : List ℝ) (a : ℝ) :
    linearSum w l (fun x => a * f x + g x) = a*linearSum w l f + linearSum w l g := by
  induction l with
  | nil => simp [linearSum]
  | cons x l ih =>
    change w x * (a*f x+g x) + linearSum w l _ = a*(w x*f x+linearSum w l f)+(w x*g x+linearSum w l g)
    rw [ih]
    ring

def rowSum (w : ℝ → ℝ) (l : List ℝ) (x : ℝ) := linearSum w l (kernel x)
def energy (w : ℝ → ℝ) (l : List ℝ) := linearSum w l (rowSum w l)

theorem row_cons (w : ℝ → ℝ) (x a : ℝ) (l : List ℝ) :
    rowSum w (a::l) x = w a * kernel a x + rowSum w l x := by
  change w a * kernel x a + rowSum w l x = _
  rw [kernel_swap x a]

theorem energy_cons (w : ℝ → ℝ) (a : ℝ) (l : List ℝ) :
    energy w (a::l) = (w a)^2 + 2*w a*rowSum w l a + energy w l := by
  change w a * rowSum w (a::l) a + linearSum w l (rowSum w (a::l)) = _
  rw [show rowSum w (a::l) = fun x => w a * kernel a x + rowSum w l x from funext (fun x => row_cons w x a l)]
  simp only [kernel_self,mul_one,sum_add_scaled]
  change w a * (w a + rowSum w l a) + (w a * rowSum w l a + energy w l) = _
  ring

theorem row_left {a b : ℝ} (ab : a ≤ b) (l : List ℝ) (w : ℝ → ℝ) (ge : ∀ y∈l,b ≤ y) :
    rowSum w l a = Real.exp (-(b-a))*rowSum w l b := by
  induction l with
  | nil => simp [rowSum,linearSum]
  | cons x l ih =>
    change w x * kernel a x + rowSum w l a = _ * (w x * kernel b x + rowSum w l b)
    rw [kernel_chain ab (ge x (by simp)),ih (fun y hy => ge _ (by simp [hy]))]
    ring

theorem energy_bound (w : ℝ → ℝ) : ∀ a l, (a::l).Pairwise (· < ·) →
    (rowSum w (a::l) a)^2 ≤ energy w (a::l) ∧
    (energy w (a::l)=0 → ∀ x∈a::l,w x=0)
  | a, [], _ => by
    simp [energy,rowSum,linearSum,kernel_self,pow_two]
  | a, b::l, h => by
    have ab := (List.pairwise_cons.mp h).1 b (by simp)
    have tail := (List.pairwise_cons.mp h).2
    have ih := energy_bound w b l tail
    let q := Real.exp (-(b-a))
    let u := rowSum w (b::l) b
    have qp : 0<q := Real.exp_pos _
    have q1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
    have rel : rowSum w (b::l) a = q*u := by
      apply row_left ab.le
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · rfl
      · exact ((List.pairwise_cons.mp tail).1 _ hy).le
    have formula : energy w (a::b::l) = (w a+q*u)^2 + (1-q^2)*u^2 + (energy w (b::l) - u^2) := by
      rw [energy_cons,rel]
      ring
    have p : 0<1-q^2 := by nlinarith [mul_pos (sub_pos.mpr q1) (show 0<1+q by positivity)]
    have z := mul_nonneg p.le (sq_nonneg u)
    have old : u^2 ≤ energy w (b::l) := ih.1
    have eq : rowSum w (a::b::l) a=w a+q*u := by rw [row_cons,kernel_self,mul_one,rel]
    constructor
    · rw [formula,eq]; linarith
    · intro e
      rw [formula] at e
      have h1 : (w a+q*u)^2=0 := by linarith [sq_nonneg (w a+q*u)]
      have h2 : (1-q^2)*u^2=0 := by linarith [sq_nonneg (w a+q*u)]
      have hu : u=0 := by simpa [p.ne'] using h2
      have ha : w a = 0 := by simpa [hu] using h1
      have hz : energy w (b::l)=0 := by simpa [hu,ha] using e
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ha
      · exact ih.2 hz x hx

/-- Strict positive definiteness of the similarity kernel on every finite subset of the line. -/
theorem kernel_positive (s : Finset ℝ) (w : ℝ → ℝ) (nz : ∃ x∈s,w x≠0) :
    0 < ∑ x∈s,w x * ∑ y∈s, kernel x y * w y := by
  have reindex (f : ℝ → ℝ) : (s.sort.map f).sum = ∑ x∈s,f x := by
    simpa only [Finset.sort_toFinset] using (List.sum_toFinset f (s.sort_nodup (· ≤ ·))).symm
  have row (x : ℝ) : rowSum w s.sort x = ∑ y∈s,kernel x y*w y := by
    simpa [rowSum,linearSum,mul_comm] using reindex (fun y => w y * kernel x y)
  have big : energy w s.sort = ∑ x∈s,w x * ∑ y∈s,kernel x y*w y := by
    unfold energy linearSum
    rw [reindex]
    simp_rw [row]
  obtain ⟨x,hx,nx⟩ := nz
  rw [←big]
  cases e : s.sort with
  | nil => have hmem : x∈s.sort := by simpa using hx
           simp [e] at hmem
  | cons a l =>
    have h := energy_bound w a l (e ▸ s.sortedLT_sort.pairwise)
    have nn := (sq_nonneg _).trans h.1
    apply lt_of_le_of_ne nn
    intro z
    have mem : x∈a::l := by rw [←e]; simpa using hx
    exact nx (h.2 z.symm _ mem)

end FragmentLine
end

section
namespace CubicalFragment
open Matrix
open scoped Kronecker
universe u

/-- A kernel whose restriction to any finite set of distinct sites is strictly
positive definite. No assumption on repetitions of a coordinate is made. -/
def StrictKernel {X : Type u} (K : X→X→ℝ) :=
  ∀ s : Finset X, (Matrix.of fun i j : s => K i j).PosDef

theorem pullback {X ι : Type u} {K : X→X→ℝ} (hk : StrictKernel K) [Fintype ι]
    (v : ι → X) (iv : Function.Injective v) : (Matrix.of fun i j => K (v i) (v j)).PosDef := by
  classical
  let s := Finset.univ.image v
  let e (i : ι) : s := ⟨v i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  exact (hk s).submatrix (show Function.Injective e from fun a b h => iv (congrArg Subtype.val h))

theorem strict_product {X Y : Type u} {K : X→X→ℝ} {H : Y→Y→ℝ}
    (hk : StrictKernel K) (hh : StrictKernel H) :
    StrictKernel (fun (x y : X × Y) => K x.1 y.1 * H x.2 y.2) := by
  classical
  intro s
  let a := s.image Prod.fst
  let b := s.image Prod.snd
  let e (x : s) : a × b := (⟨x.1.1,Finset.mem_image_of_mem _ x.2⟩,⟨x.1.2,Finset.mem_image_of_mem _ x.2⟩)
  have inj : Function.Injective e := by
    intro x y eq
    exact Subtype.ext (Prod.ext (congrArg (fun t : a×b => t.1.val) eq) (congrArg (fun t : a×b => t.2.val) eq))
  exact ((hk a).kronecker (hh b)).submatrix inj

theorem strict_pi (n : ℕ) (X : Fin n → Type u) (K : (i : Fin n) → X i → X i → ℝ)
    (hk : ∀ i, StrictKernel (K i)) :
    StrictKernel (fun x y : (i : Fin n) → X i => ∏ i,K i (x i) (y i)) := by
  classical
  induction n with
  | zero =>
    intro s
    have one : (Matrix.of fun x y : s => ∏ i : Fin 0,K i (x.val i) (y.val i))=1 := by
      ext x y
      have e : x=y := Subtype.ext (funext fun i => Fin.elim0 i)
      simp [Matrix.one_apply,e]
    rw [one]
    exact Matrix.PosDef.one
  | succ n ih =>
    intro s
    let e (x : s) : X 0 × ((i : Fin n) → X i.succ) := (x.val 0,fun i => x.val i.succ)
    have inj : Function.Injective e := by
      intro x y eq
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg Prod.fst eq
      · exact congrFun (congrArg Prod.snd eq) j
    have tail := ih (fun i => X i.succ) (fun i => K i.succ) (fun i => hk i.succ)
    simpa only [Fin.prod_univ_succ,e] using pullback (strict_product (hk 0) tail) e inj

theorem strict_line : StrictKernel FragmentLine.kernel := by
  classical
  intro s
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply,FragmentLine.kernel_swap]
  · intro w nw
    let f (x : ℝ) := if h : x∈s then w ⟨x,h⟩ else 0
    have val (i : s) : f i = w i := by simp [f,i.property]
    have nz : ∃ x∈s, f x ≠ 0 := by
      by_contra! bad
      apply nw
      funext i
      exact (val i).symm.trans (bad _ i.property)
    have h := FragmentLine.kernel_positive s f nz
    simp_rw [←Finset.sum_attach s] at h
    simpa only [Matrix.of_apply,Finset.attach_eq_univ,val,Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial] using h

end CubicalFragment
end

section
namespace CubicalFragment
open Matrix FragmentLine

/-- States zero and two fix the lower and upper endpoints. State one
leaves a coordinate free. The same three labels index the interpolation sites. -/
abbrev Tag := Fin 3

theorem cases_tag (a : Tag) : a=0 ∨ a=1 ∨ a=2 := by fin_cases a <;> decide

def site (r p : ℝ) (a : Tag) := p + ![-r,0,r] a

@[simp] theorem site_low (r p : ℝ) : site r p 0 = p-r := rfl
@[simp] theorem site_mid (r p : ℝ) : site r p 1 = p := by change p+0=p; rw [add_zero]
@[simp] theorem site_high (r p : ℝ) : site r p 2 = p+r := rfl

def weight (r : ℝ) (a s : Tag) :=
  if s=1 then (if a=1 then gap r else (1+Real.exp (-r))⁻¹) else if a=s then 1 else 0

def project (p q : ℝ) (s : Tag) : Tag := if p<q then 2 else if q<p then 0 else s

/-- The source endpoint closest to the target coordinate interval.
For a free source this is its near endpoint, for a fixed source it is that site. -/
def nearest (p q : ℝ) (s : Tag) : Tag := if s=1 then (if p<q then 0 else 2) else s

def attenuation (r p q : ℝ) (s : Tag) :=
  if p=q then 1 else kernel (site r p (project p q s)) (site r q (nearest p q s))

def feature (r p q : ℝ) (a s : Tag) := ∑ t : Tag, kernel (site r p a) (site r q t)*weight r t s

def gram (r p q : ℝ) (a s : Tag) := ∑ t : Tag, weight r t a * feature r p q t s

theorem site_bounds {r : ℝ} (hr : 0≤r) (p : ℝ) (a : Tag) :
    p-r ≤ site r p a ∧ site r p a ≤ p+r := by
  rcases cases_tag a with rfl|rfl|rfl <;> simp only [site_low,site_mid,site_high] <;> constructor <;> linarith

theorem site_inj {r : ℝ} (hr : 0<r) (p : ℝ) : Function.Injective (site r p) := by
  intro a b e
  rcases cases_tag a with rfl|rfl|rfl <;> rcases cases_tag b with rfl|rfl|rfl <;> first | rfl | (simp only [site_low,site_mid,site_high] at e; exfalso; linarith)

theorem kernel_between {x y z : ℝ} (xy : x ≤ y) (yz : y ≤ z) : kernel x z=kernel x y*kernel y z := by
  rw [kernel_chain xy yz]
  simp [kernel,abs_of_nonpos (by linarith : x-y≤0),abs_of_nonneg (by linarith : 0≤y-x)]

theorem kernel_between_rev {x y z : ℝ} (xy : y ≤ x) (yz : z ≤ y) : kernel x z=kernel x y*kernel y z := by
  rw [kernel_swap x z,kernel_between yz xy,kernel_swap z y,kernel_swap y x,mul_comm]

theorem feature_fixed (r p q : ℝ) (a s : Tag) (h : s≠1) :
    feature r p q a s=kernel (site r p a) (site r q s) := by
  simp [feature,weight,h]

theorem feature_free_ends {r : ℝ} (hr : 0≤r) (q : ℝ) (a : Tag) :
    feature r q q a 1=1 := by
  let u := Real.exp (-r)
  have h : 0<1+u := by dsimp [u]; positivity
  have two : Real.exp (-(r+r))=u*u := by simp [u,neg_add,Real.exp_add]
  have K (x y : ℝ) (z : ℝ) (eq : |x-y|=z) : kernel x y=Real.exp (-z) := by rw [kernel,eq]
  have zero (x : ℝ) : kernel x x=1 := kernel_self _
  have left : kernel (q-r) q=u := K _ _ _ (by rw [abs_of_nonpos (by linarith : q-r-q≤0)];ring)
  have right : kernel q (q+r)=u := K _ _ _ (by rw [abs_of_nonpos (by linarith : q-(q+r)≤0)];ring)
  have far := kernel_between (by linarith : q-r≤q) (by linarith : q≤q+r)
  rw [left,right] at far
  have left' : kernel q (q-r)=u := (kernel_swap ..).trans left
  have right' : kernel (q+r) q=u := (kernel_swap ..).trans right
  have far' : kernel (q+r) (q-r)=u*u := (kernel_swap ..).trans far
  have F (x : Tag) : feature r q q x 1 = kernel (site r q x) (q-r)*(1+u)⁻¹ +
      kernel (site r q x) q*((1-u)/(1+u)) + kernel (site r q x) (q+r)*(1+u)⁻¹ := by
    simp [feature,weight,Fin.sum_univ_three,gap,u,site_low,site_mid,site_high]
  rw [F]
  rcases cases_tag a with rfl|rfl|rfl <;> simp only [site_low,site_mid,site_high,kernel_self,left,right,far,left',right',far']
    <;> field_simp <;> ring

theorem feature_factor {r p q : ℝ} (hr : 0≤r) (sep : p=q ∨ 2*r < |q-p|) (a s : Tag) :
    feature r p q a s = feature r p p a (project p q s)*attenuation r p q s := by
  rcases eq_or_ne p q with rfl|ne
  · simp [project,attenuation]
  have dif := sep.resolve_left ne
  have kernel_split (t : Tag) :
      kernel (site r p a) (site r q t) =
        kernel (site r p a) (site r p (project p q s)) *
        (kernel (site r p (project p q s)) (site r q (nearest p q 1)) *
          kernel (site r q (nearest p q 1)) (site r q t)) := by
    rcases lt_or_gt_of_ne ne with pq|qp
    · rw [abs_of_nonneg (by linarith)] at dif
      simp only [project,nearest,if_pos pq,if_pos rfl]
      change kernel (site r p a) (site r q t) = kernel (site r p a) (p+r) *
        (kernel (p+r) (q+ -r) * kernel (q+ -r) (site r q t))
      have i := (site_bounds hr p a).2
      have j : p+r ≤ q+ -r := by linarith
      have k : q+ -r ≤ site r q t := (site_bounds hr q t).1
      rw [←kernel_between j k,←kernel_between i (j.trans k)]
    · rw [abs_of_nonpos (by linarith)] at dif
      simp only [project,nearest,if_neg qp.not_gt,if_pos qp,if_pos rfl]
      change kernel (site r p a) (site r q t) = kernel (site r p a) (p+ -r) *
        (kernel (p+ -r) (q+r) * kernel (q+r) (site r q t))
      have i : p+ -r ≤ site r p a := (site_bounds hr p a).1
      have j : q+r ≤ p+ -r := by linarith
      have k := (site_bounds hr q t).2
      rw [←kernel_between_rev j k,←kernel_between_rev i (k.trans j)]
  have fix : project p q s ≠ 1 := by
    rcases lt_or_gt_of_ne ne with l|g
    · simp [project,l]
    · simp [project,g,g.not_gt]
  rw [feature_fixed _ _ _ _ _ fix,attenuation,if_neg ne]
  by_cases free : s=1
  · subst s
    unfold feature
    simp_rw [kernel_split,mul_assoc,←Finset.mul_sum]
    change _ * (_ * feature r q q (nearest p q 1) 1) = _
    rw [feature_free_ends hr]
    ring
  · rw [feature_fixed _ _ _ _ _ free]
    simp only [nearest,if_neg free]
    rcases lt_or_gt_of_ne ne with pq|qp
    · have i := (site_bounds hr p a).2
      rw [abs_of_nonneg (by linarith)] at dif
      apply kernel_between
      · simpa [project,pq,site] using i
      · have := (site_bounds hr q s).1; simp only [project,if_pos pq,site_high]; linarith
    · rw [abs_of_nonpos (by linarith)] at dif
      apply kernel_between_rev
      · simpa [project,qp.not_gt,qp,site,sub_eq_add_neg] using (site_bounds hr p a).1
      · have := (site_bounds hr q s).2; simp only [project,if_neg qp.not_gt,if_pos qp,site_low]; linarith

theorem gram_factor {r p q : ℝ} (hr : 0≤r) (sep : p=q ∨ 2*r < |q-p|) (a s : Tag) :
    gram r p q a s = gram r p p a (project p q s) * attenuation r p q s := by
  unfold gram
  simp_rw [feature_factor hr sep,←mul_assoc,Finset.sum_mul]

end CubicalFragment
end

section
namespace CubicalFragment
open Matrix
open scoped Kronecker

theorem site_tag_inj {r : ℝ} (hr : 0<r) (v : Finset ℝ)
    (sep : ∀ p∈v,∀ q∈v,p≠q → 2*r < |q-p|) :
    Function.Injective (fun z : (v × Tag) => site r z.1 z.2) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ eq
  have e : p=q := by
    by_contra ne
    have d := sep p p.2 q q.2 (fun ev => ne (Subtype.ext ev))
    have i := site_bounds hr.le p a
    have j := site_bounds hr.le q b
    change site r p a = site r q b at eq
    rcases le_total (p:ℝ) q with pq|qp
    · rw [abs_of_nonneg (sub_nonneg.mpr pq)] at d; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr qp)] at d; linarith
  subst q
  exact Prod.ext rfl (site_inj hr p eq)

def weights (r : ℝ) (v : Finset ℝ) : Matrix (v × Tag) (v × Tag) ℝ :=
  Matrix.of fun a s => if a.1=s.1 then weight r a.2 s.2 else 0

theorem weights_apply {r : ℝ} {v : Finset ℝ} (x : v × Tag → ℝ) (p : v) (a : Tag) :
    ((weights r v) *ᵥ x) (p,a) = ∑ s,weight r a s*x (p,s) := by
  classical
  simp [mulVec,dotProduct,Fintype.sum_prod_type,weights,ite_mul,Finset.sum_ite_eq,eq_comm]

theorem weights_injective {r : ℝ} (hr : 0<r) (v : Finset ℝ) : Function.Injective (weights r v).mulVec := by
  intro x y eq
  funext z
  obtain ⟨p,a⟩ := z
  have row (i : Tag) := congrFun eq (p,i)
  simp only [weights_apply,Fin.sum_univ_three,weight,if_pos rfl] at row
  have m := row 1
  simp at m
  have nz := (FragmentLine.gap_pos hr).ne'
  have same : x (p,1) = y (p,1) := m.resolve_right nz
  rcases cases_tag a with rfl|rfl|rfl
  · have := row 0; simpa [same] using this
  · exact same
  · have := row 2; simpa [same] using this

theorem strict_line_gram {r : ℝ} (hr : 0<r) (v : Finset ℝ)
    (sep : ∀ p∈v,∀ q∈v,p≠q → 2*r < |q-p|) :
    StrictKernel (fun a b : v × Tag => gram r a.1 b.1 a.2 b.2) := by
  classical
  let loc (z : v × Tag) := site r z.1 z.2
  let K := Matrix.of (fun z w : v × Tag => FragmentLine.kernel (loc z) (loc w))
  let W := weights r v
  have pd : K.PosDef := pullback strict_line loc (site_tag_inj hr v sep)
  have gram_eq (x y : v × Tag) : (Wᴴ*K*W) x y = gram r x.1 y.1 x.2 y.2 := by
    simp only [W,K,loc,Matrix.mul_apply,Matrix.conjTranspose_apply,weights,Matrix.of_apply,star_trivial,
      Fintype.sum_prod_type,gram,feature]
    simp_rw [ite_mul,zero_mul,mul_ite,mul_zero]
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
    simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  intro s
  have spd := pd.conjTranspose_mul_mul_same (weights_injective hr v)
  have eq : Wᴴ*K*W = Matrix.of (fun x y : v × Tag => gram r x.1 y.1 x.2 y.2) := by
    ext x y; exact gram_eq x y
  rw [eq] at spd
  exact spd.submatrix (Subtype.val_injective (p:=fun z => z∈s))

end CubicalFragment
end

section
namespace CubicalFragment
open Matrix

abbrev Centers (n : ℕ) := Fin n → ℝ
abbrev Signs (n : ℕ) := Fin n → Tag
abbrev ProperSigns (n : ℕ) := {a : Signs n // ∃ i,a i ≠ 1}
abbrev Faces {n : ℕ} (F : Finset (Centers n)) := F × ProperSigns n

def separatedAt {n : ℕ} (F : Finset (Centers n)) (r : ℝ) :=
  ∀ p∈F, ∀ q∈F, ∀ i, p i≠q i → 2*r < |q i-p i|

def projection {n : ℕ} (p q : Centers n) (a : Signs n) : Signs n := fun i => project (p i) (q i) (a i)

theorem projection_proper {n : ℕ} (p q : Centers n) (a : ProperSigns n) :
    ∃ i,projection p q a.val i ≠ 1 := by
  obtain ⟨i,hi⟩ := a.property
  refine ⟨i,?_⟩
  unfold projection project
  split_ifs <;> first | decide | exact hi

def faceAt {n : ℕ} {F : Finset (Centers n)} (q : F) (s : Faces F) : Faces F :=
  (q,⟨projection q s.1 s.2.val,projection_proper ..⟩)

def factor {n : ℕ} (r : ℝ) (p q : Centers n) (s : Signs n) := ∏ i,attenuation r (p i) (q i) (s i)

/-- The coefficient indexed by a target and source proper face. The whole
mass of the projected source goes to its unique clamped face in the target.
Its coefficient is the product of the coordinate exponential attenuations. -/
def fragmentSystem {n : ℕ} (F : Finset (Centers n)) (r : ℝ) : Matrix (Faces F) (Faces F) ℝ :=
  Matrix.of fun t s => if t=faceAt t.1 s then factor r t.1 s.1 s.2.val else 0

def energyMatrix {n : ℕ} (F : Finset (Centers n)) (r : ℝ) : Matrix (Faces F) (Faces F) ℝ :=
  Matrix.of fun a b => ∏ i,gram r (a.1.val i) (b.1.val i) (a.2.val i) (b.2.val i)

def localMatrix {n : ℕ} (F : Finset (Centers n)) (r : ℝ) : Matrix (Faces F) (Faces F) ℝ :=
  Matrix.of fun a b => if a.1=b.1 then energyMatrix F r a b else 0

theorem positive_energy {n : ℕ} (F : Finset (Centers n)) {r : ℝ} (hr : 0<r) (sep : separatedAt F r) :
    (energyMatrix F r).PosDef := by
  classical
  let sites (i : Fin n) := F.image (fun p => p i)
  let X (i : Fin n) := (sites i) × Tag
  let K (i : Fin n) (x y : X i) := gram r x.1.val y.1.val x.2 y.2
  have individual (i : Fin n) : StrictKernel (K i) := by
    apply strict_line_gram hr
    intro p hp q hq ne
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hq
    exact sep P hP Q hQ i ne
  let e (a : Faces F) (i : Fin n) : X i := (⟨a.1.val i,Finset.mem_image_of_mem _ a.1.property⟩,a.2.val i)
  have inj : Function.Injective e := by
    intro a b he
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · exact congrArg (fun z : X i => z.1.val) (congrFun he i)
    · exact congrArg (fun z : X i => z.2) (congrFun he i)
  exact pullback (strict_pi n X K individual) e inj

theorem gram_matrix_eq {n : ℕ} (F : Finset (Centers n)) {r : ℝ} (hr : 0≤r) (sep : separatedAt F r) :
    energyMatrix F r = localMatrix F r * fragmentSystem F r := by
  classical
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (faceAt a.1 b)]
  · change (∏ i,gram r (a.1.val i) (b.1.val i) (a.2.val i) (b.2.val i)) = _
    simp only [localMatrix,fragmentSystem,Matrix.of_apply,faceAt,ite_true,energyMatrix,factor,projection]
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h : a.1.val i = b.1.val i ∨ 2*r < |b.1.val i - a.1.val i| := by
      by_cases eq : a.1.val i = b.1.val i
      · exact Or.inl eq
      · exact Or.inr (sep _ a.1.property _ b.1.property i eq)
    exact gram_factor hr h _ _
  · intro t _ ne
    by_cases e : a.1=t.1
    · have diff : t ≠ faceAt t.1 b := by simpa [←e] using ne
      simp [fragmentSystem,diff]
    · simp [localMatrix,e]
  · simp

theorem fragment_invertible_positive {n : ℕ} (F : Finset (Centers n)) {r : ℝ} (hr : 0<r)
    (sep : separatedAt F r) : IsUnit (fragmentSystem F r) := by
  have h := (positive_energy F hr sep).mulVec_injective
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y eq
  apply h
  rw [gram_matrix_eq F hr.le sep,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,eq]

end CubicalFragment
end

section
namespace CubicalFragment

def faceLower (r q : ℝ) (a : Tag) := if a=2 then q+r else q-r
def faceUpper (r q : ℝ) (a : Tag) := if a=0 then q-r else q+r

/-- Classification against the target interval by the actual endpoints of the
source face; zero means its lower endpoint and two its upper endpoint. -/
def clampedTag (r p q : ℝ) (a : Tag) : Tag :=
  if faceUpper r q a ≤ p-r then 0 else if p+r ≤ faceLower r q a then 2 else 1

def distToFace (r q x : ℝ) (a : Tag) :=
  max (faceLower r q a - x) (max (x - faceUpper r q a) 0)

theorem clamped_eq {r p q : ℝ} (hr : 0<r) (sep : p=q ∨ 2*r < |q-p|) (a : Tag) :
    clampedTag r p q a = project p q a := by
  rcases eq_or_ne p q with rfl|ne
  · rcases cases_tag a with rfl|rfl|rfl <;> simp [clampedTag,project,faceLower,faceUpper,
      show ¬p+r ≤ p-r by linarith]
  have d := sep.resolve_left ne
  rcases lt_or_gt_of_ne ne with pq|qp
  · rw [abs_of_nonneg (by linarith)] at d
    rcases cases_tag a with rfl|rfl|rfl <;> simp [clampedTag,project,pq,faceLower,faceUpper,
      show ¬q-r≤p-r by linarith,show ¬q+r≤p-r by linarith,show p+r≤q-r by linarith,show p+r≤q+r by linarith]
  · rw [abs_of_nonpos (by linarith)] at d
    rcases cases_tag a with rfl|rfl|rfl <;> simp [clampedTag,project,qp,qp.not_gt,faceLower,faceUpper,
      show q-r≤p-r by linarith,show q+r≤p-r by linarith]

theorem attenuation_geom {r p q : ℝ} (hr : 0<r) (sep : p=q ∨ 2*r < |q-p|) (a : Tag) :
    attenuation r p q a = Real.exp (-distToFace r q (site r p (clampedTag r p q a)) a) := by
  rw [clamped_eq hr sep]
  rcases eq_or_ne p q with rfl|ne
  · rcases cases_tag a with rfl|rfl|rfl <;>
      simp [attenuation,distToFace,project,faceLower,faceUpper,site_low,site_mid,site_high,hr.le,show -r ≤ 0 by linarith]
  have d := sep.resolve_left ne
  unfold attenuation
  rw [if_neg ne,FragmentLine.kernel]
  congr 2
  rcases lt_or_gt_of_ne ne with pq|qp
  · rw [abs_of_nonneg (by linarith)] at d
    rcases cases_tag a with rfl|rfl|rfl <;>
      simp [project,nearest,pq,site_low,site_high,distToFace,faceLower,faceUpper,abs_eq_max_neg,max_def] <;>
      split_ifs <;> linarith
  · rw [abs_of_nonpos (by linarith)] at d
    rcases cases_tag a with rfl|rfl|rfl <;>
      simp [project,nearest,qp,qp.not_gt,site_low,site_high,distToFace,faceLower,faceUpper,abs_eq_max_neg,max_def] <;>
      split_ifs <;> linarith

theorem geometric_entry {n : ℕ} (F : Finset (Centers n)) {r : ℝ} (hr : 0<r) (sep : separatedAt F r)
    (t s : Faces F) :
    fragmentSystem F r t s =
      if (∀ i,t.2.val i = clampedTag r (t.1.val i) (s.1.val i) (s.2.val i))
      then Real.exp (-(∑ i,distToFace r (s.1.val i) (site r (t.1.val i) (t.2.val i)) (s.2.val i)))
      else 0 := by
  have h (i : Fin n) : t.1.val i=s.1.val i ∨ 2*r < |s.1.val i - t.1.val i| :=
    (eq_or_ne _ _).imp_right (sep _ t.1.property _ s.1.property _)
  have face : t=faceAt t.1 s ↔ ∀ i,t.2.val i=clampedTag r (t.1.val i) (s.1.val i) (s.2.val i) := by
    simp_rw [clamped_eq hr (h _)]
    exact ⟨fun e i => congrFun (congrArg (fun z : Faces F => z.2.val) e) i,
      fun e => Prod.ext rfl (Subtype.ext (funext e))⟩
  simp only [fragmentSystem,Matrix.of_apply,face]
  split_ifs with hit
  · simp only [factor,attenuation_geom hr (h _),←hit]
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
  · rfl

end CubicalFragment
end

section
namespace CubicalFragment
open Matrix

@[simp] theorem site_zero_radius (p : ℝ) (t : Tag) : site 0 p t = p := by
  rcases cases_tag t with rfl|rfl|rfl <;> simp only [site_low,site_mid,site_high] <;> ring

@[simp] theorem attenuation_zero (p q : ℝ) (s : Tag) : attenuation 0 p q s=FragmentLine.kernel p q := by
  by_cases e : p=q
  · simp [e,attenuation]
  · simp [attenuation,e]

def centerKernel {n : ℕ} (p q : Centers n) := ∏ i,FragmentLine.kernel (p i) (q i)

theorem positive_centers {n : ℕ} (F : Finset (Centers n)) :
    (Matrix.of fun p q : F => centerKernel p.val q.val).PosDef :=
  (strict_pi n (fun _ => ℝ) (fun _ => FragmentLine.kernel) (fun _ => strict_line)) F

def matchPattern {n : ℕ} (I : Finset (Fin n)) (a u : Signs n) := ∀ i∈I, a i=u i

instance decidablePattern {n : ℕ} (I : Finset (Fin n)) (a u : Signs n) : Decidable (matchPattern I a u) :=
  inferInstanceAs (Decidable (∀ i∈I,a i=u i))

def marginal {n : ℕ} {F : Finset (Centers n)} (x : Faces F → ℝ) (I : Finset (Fin n))
    (u : Signs n) (p : F) := ∑ a : ProperSigns n, if matchPattern I a.val u then x (p,a) else 0

def equalCoords {n : ℕ} (I : Finset (Fin n)) (p q : Centers n) := I.filter fun i => p i=q i

theorem off_project {p q : ℝ} (ne : p ≠ q) (a : Tag) : project p q a=project p q 0 := by
  rcases lt_or_gt_of_ne ne with h|h
  · simp [project,h]
  · simp [project,h,h.not_gt]

theorem mask_projection {n : ℕ} (I : Finset (Fin n)) (p q : Centers n) (a u : Signs n) :
    matchPattern I (projection p q a) u ↔
      (∀ i∈I,p i≠q i → project (p i) (q i) 0=u i) ∧ matchPattern (equalCoords I p q) a u := by
  constructor
  · intro h
    refine ⟨fun i hi ne => ?_,fun i hi => ?_⟩
    · simpa [projection,off_project ne] using h i hi
    · obtain ⟨iv,eq⟩ := Finset.mem_filter.mp hi
      simpa [projection,project,eq] using h i iv
  · rintro ⟨off,on⟩ i hi
    by_cases eq : p i=q i
    · simpa [projection,project,eq] using on i (Finset.mem_filter.mpr ⟨hi,eq⟩)
    · simpa [projection,off_project eq] using off i hi eq

theorem test_system {n : ℕ} (F : Finset (Centers n)) (x : Faces F → ℝ)
    (zero : fragmentSystem F 0 *ᵥ x=0) (p : F) (test : ProperSigns n → ℝ) :
    ∑ q : F, centerKernel p.val q.val *
      ∑ s : ProperSigns n, test (faceAt p (q,s)).2 * x (q,s) = 0 := by
  classical
  have row (a : ProperSigns n) := congrFun zero (p,a)
  have eq : (∑ a : ProperSigns n,test a*((fragmentSystem F 0)*ᵥ x) (p,a))=0 := by simp [zero]
  rw [←eq]
  simp only [Matrix.mulVec,dotProduct,fragmentSystem,Matrix.of_apply,Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (faceAt p (q,s)).2]
  · simp [faceAt,factor,centerKernel,attenuation_zero,mul_left_comm]
  · intro a _ ne
    have diff : (p,a) ≠ faceAt p (q,s) := fun e => ne (congrArg Prod.snd e)
    simp [diff]
  · simp

theorem marginal_equations {n : ℕ} (F : Finset (Centers n)) (x : Faces F → ℝ)
    (zero : fragmentSystem F 0 *ᵥ x=0) (I : Finset (Fin n))
    (lower : ∀ J, J ⊂ I → ∀ u p, marginal x J u p=0) (u : Signs n) (p : F) :
    (∑ q : F, if (∀ i∈I, p.val i=q.val i) then centerKernel p.val q.val * marginal x I u q else 0)=0 := by
  classical
  let test (a : ProperSigns n) : ℝ := if matchPattern I a.val u then 1 else 0
  conv_rhs => rw [←test_system F x zero p test]
  apply Finset.sum_congr rfl
  intro q _
  let J := equalCoords I p.val q.val
  have test_eq (a : ProperSigns n) : test (faceAt p (q,a)).2 =
      if (∀ i∈I,p.val i≠q.val i → project (p.val i) (q.val i) 0=u i) ∧ matchPattern J a.val u then 1 else 0 := by
    simp only [test,faceAt,mask_projection,J]
  by_cases all : ∀ i∈I,p.val i=q.val i
  · have je : J=I := Finset.filter_true_of_mem all
    have off (i : Fin n) (hi : i∈I) (ne : p.val i≠q.val i) := (ne (all i hi)).elim (C:=project (p.val i) (q.val i) 0=u i)
    simp only [if_pos all,test_eq,propext (iff_true_intro off),true_and,je,marginal,ite_mul,one_mul,zero_mul]
  · have less : J ⊂ I := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _,fun eq => all (fun i hi => ?_)⟩
      exact (Finset.mem_filter.mp (show i∈J from eq ▸ hi)).2
    by_cases off : ∀ i∈I,p.val i≠q.val i → project (p.val i) (q.val i) 0=u i
    · have h := lower J less u q
      simp only [test_eq,if_neg all,propext (iff_true_intro off),true_and,ite_mul,one_mul,zero_mul]
      change 0 = _ * marginal x J u q
      rw [h,mul_zero]
    · simp [all,test_eq,off]

theorem all_marginals_zero {n : ℕ} (F : Finset (Centers n)) (x : Faces F → ℝ)
    (zero : fragmentSystem F 0 *ᵥ x=0) (I : Finset (Fin n)) (u : Signs n) (p : F) :
    marginal x I u p=0 := by
  classical
  induction I using Finset.strongInductionOn generalizing u p with
  | _ I ih =>
    let fiber := Finset.univ.filter fun q : F => ∀ i∈I,p.val i=q.val i
    have mem : p∈fiber := by simp [fiber]
    let K := Matrix.of fun a b : fiber => centerKernel a.val.val b.val.val
    have pd : K.PosDef := (positive_centers F).submatrix (Subtype.val_injective (p:=fun q => q∈fiber))
    let w (z : fiber) := marginal x I u z.val
    have kernel : K *ᵥ w = 0 := by
      funext z
      have agree := (Finset.mem_filter.mp z.property).2
      have eq (q : F) : (∀ i∈I, z.val.val i = q.val i) ↔ q∈fiber := by
        simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun h i hi => (agree _ hi).trans (h _ hi),fun h i hi => (agree _ hi).symm.trans (h _ hi)⟩
      have h := marginal_equations F x zero I ih u z.val
      simp_rw [eq] at h
      rw [←Finset.sum_filter] at h
      change (∑ a : fiber,centerKernel z.val.val a.val.val * marginal x I u a.val)=0
      rw [← Finset.attach_eq_univ, Finset.sum_attach fiber (fun a => centerKernel z.val.val a.val * marginal x I u a)]
      simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using h
    have wz := pd.mulVec_injective (kernel.trans (Matrix.mulVec_zero _).symm)
    exact congrFun wz ⟨p,mem⟩

theorem fragment_invertible_zero {n : ℕ} (F : Finset (Centers n)) : IsUnit (fragmentSystem F 0) := by
  classical
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b eq
  have zero : fragmentSystem F 0 *ᵥ (a-b)=0 := by rw [Matrix.mulVec_sub,eq,sub_self]
  funext z
  obtain ⟨p,s⟩ := z
  have h := all_marginals_zero F (a-b) zero Finset.univ s.val p
  have iff_s (t : ProperSigns n) : matchPattern Finset.univ t.val s.val ↔ t=s := by
    constructor
    · exact fun e => Subtype.ext (funext (fun i => e i (Finset.mem_univ _)))
    · rintro rfl i _; rfl
  simpa [marginal,iff_s,sub_eq_zero] using h

/-- Exactly the requested admissible interval, with the singular-looking
zero-radius endpoint handled by the coordinate marginal filtration. -/
theorem all_admissible_radii {n : ℕ} (F : Finset (Centers n)) (r : ℝ)
    (hr : 0 ≤ r) (sep : separatedAt F r) : IsUnit (fragmentSystem F r) := by
  rcases hr.eq_or_lt with e|p
  · rw [←e]; exact fragment_invertible_zero F
  · exact fragment_invertible_positive F p sep

end CubicalFragment
end

section
namespace CubicalFragment

/-- The minimum of half the nonzero coordinate gaps, with an empty minimum
equal to infinity (in particular for a singleton). -/
def halfGap {n : ℕ} (F : Finset (Centers n)) : WithTop ℝ :=
  (Finset.univ : Finset (F × F × Fin n)).inf fun z =>
    if z.1.val z.2.2 = z.2.1.val z.2.2 then ⊤
    else ((|z.2.1.val z.2.2 - z.1.val z.2.2|/2 : ℝ) : WithTop ℝ)

theorem below_halfGap {n : ℕ} (F : Finset (Centers n)) (r : ℝ) :
    (r : WithTop ℝ) < halfGap F ↔ separatedAt F r := by
  rw [halfGap,Finset.lt_inf_iff (WithTop.coe_lt_top r)]
  constructor
  · intro h p hp q hq i ne
    have t := h ((⟨p,hp⟩ : F),(⟨q,hq⟩ : F),i) (Finset.mem_univ _)
    simp only [if_neg ne,WithTop.coe_lt_coe] at t
    linarith
  · rintro h ⟨p,q,i⟩ _
    by_cases e : p.val i=q.val i
    · simp [e]
    · simp only [if_neg e,WithTop.coe_lt_coe]
      linarith [h p p.property q q.property i e]

/-- The set of candidate radii where the square system is invertible. -/
def solvabilitySet {n : ℕ} (F : Finset (Centers n)) : Set ℝ :=
  {r | 0≤r ∧ separatedAt F r ∧ IsUnit (fragmentSystem F r)}

/-- Question 8.1: the whole interval below the coordinate half-gap works,
including the degenerate endpoint at zero. -/
theorem full_interval {n : ℕ} (F : Finset (Centers n)) :
    solvabilitySet F = {r : ℝ | 0≤r ∧ (r : WithTop ℝ)<halfGap F} := by
  ext r
  change (0≤r ∧ separatedAt F r ∧ IsUnit (fragmentSystem F r)) ↔ _
  simp only [Set.mem_setOf_eq,below_halfGap]
  exact ⟨fun ⟨p,s,_⟩ => ⟨p,s⟩,fun ⟨p,s⟩ => ⟨p,s,all_admissible_radii F r p s⟩⟩

end CubicalFragment
end
