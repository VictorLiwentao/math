module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.Filter
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

section

namespace SparseMasks
noncomputable section
open Finset Filter Topology

def sample (i : Fin 9) : ℝ := (i.val+1)/10
theorem sample_pos (i : Fin 9) : 0<sample i := by unfold sample; positivity
theorem sample_inj : Function.Injective sample := by
  intro i j h
  have eq : (i.val:ℝ)=j.val := by unfold sample at h; linarith
  apply Fin.ext; exact_mod_cast eq

structure Gate where
  slope : ℝ
  curve : ℝ
  offset : ℝ
  secondSlope : ℝ
  secondOffset : ℝ
  uu : ℝ
  uv : ℝ
  vu : ℝ
  bias₁ : ℝ
  bias₂ : ℝ

def arg₁ (g : Gate) (z : ℝ) := g.slope*z+g.curve*z^2+g.offset
def arg₂ (g : Gate) (z : ℝ) := g.secondSlope*z+g.secondOffset
def result₁ (g : Gate) (z : ℝ) := g.uu*max (arg₁ g z) 0+g.uv*max (arg₂ g z) 0+g.bias₁
def result₂ (g : Gate) (z : ℝ) := g.vu*max (arg₁ g z) 0+g.bias₂

theorem three_values {a b c x y z : ℝ} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    a=0 ∧ b=0 := by
  have e₁ : (x-y)*(a*(x+y)+b)=0 := by linear_combination hx-hy
  have e₂ : (x-z)*(a*(x+z)+b)=0 := by linear_combination hx-hz
  have p := (mul_eq_zero.mp e₁).resolve_left (sub_ne_zero.mpr xy)
  have q := (mul_eq_zero.mp e₂).resolve_left (sub_ne_zero.mpr xz)
  have e : a*(y-z)=0 := by linear_combination p-q
  have u := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr yz)
  exact ⟨u,by simpa [u] using p⟩

def gateValue (on : Bool) : ℝ := if on then 1 else 0

theorem sample_obstruction (g : Gate) :
    ¬∀i : Fin 9, result₁ g (sample i)=(sample i)^2 ∧ result₂ g (sample i)=sample i := by
  intro fit
  let pattern (i : Fin 9) := (decide (0≤arg₁ g (sample i)),decide (0≤arg₂ g (sample i)))
  obtain ⟨c,hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f:=pattern) (n:=2) (by decide)
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp hc
  have hi' : pattern i=c := (mem_filter.mp hi).2
  have hj' : pattern j=c := (mem_filter.mp hj).2
  have hk' : pattern k=c := (mem_filter.mp hk).2
  let u := gateValue c.1
  let v := gateValue c.2
  have relu (x : ℝ) : max x 0=gateValue (decide (0≤x))*x := by
    by_cases e : 0≤x <;> simp [gateValue,e,max_eq_left,max_eq_right,le_of_not_ge]
  have cuts (l : Fin 9) (h : pattern l=c) :
      max (arg₁ g (sample l)) 0=u*arg₁ g (sample l) ∧
      max (arg₂ g (sample l)) 0=v*arg₂ g (sample l) := by
    rw [relu,relu]; exact ⟨congrArg (fun z : Bool × Bool => gateValue z.1*_) h,
      congrArg (fun z : Bool × Bool => gateValue z.2*_) h⟩
  have equations (l : Fin 9) (h : pattern l=c) :
      (g.uu*u*g.curve-1)*(sample l)^2+(g.uu*u*g.slope+g.uv*v*g.secondSlope)*(sample l)+
          (g.uu*u*g.offset+g.uv*v*g.secondOffset+g.bias₁)=0 ∧
      (g.vu*u*g.curve)*(sample l)^2+(g.vu*u*g.slope-1)*(sample l)+(g.vu*u*g.offset+g.bias₂)=0 := by
    obtain ⟨p,q⟩ := fit l; unfold result₁ at p; unfold result₂ at q
    rw [(cuts l h).1,(cuts l h).2] at p; rw [(cuts l h).1] at q
    unfold arg₁ arg₂ at p; unfold arg₁ at q
    constructor <;> first | linear_combination p | linear_combination q
  have e := equations i hi'; have f := equations j hj'; have q := equations k hk'
  have a := three_values (sample_inj.ne ij) (sample_inj.ne ik) (sample_inj.ne jk) e.1 f.1 q.1
  have b := three_values (sample_inj.ne ij) (sample_inj.ne ik) (sample_inj.ne jk) e.2 f.2 q.2
  rcases mul_eq_zero.mp b.1 with h|h
  · rw [h] at b; simp at b
  · rw [h] at a; simp at a

abbrev Vec (n : ℕ) := Fin n → ℝ
structure Mask (n : ℕ) where
  incoming : Fin n → Fin n → Bool
  outgoing : Fin n → Fin n → Bool
structure Net (n : ℕ) where
  W : Fin n → Vec n
  V : Fin n → Vec n
  b : Vec n
  c : Vec n

def supports {n} (m : Mask n) (p : Net n) :=
  (∀u s,m.incoming u s=false → p.W u s=0) ∧ (∀i u,m.outgoing i u=false → p.V i u=0)
def hidden {n} (p : Net n) (x : Vec n) (u : Fin n) := max ((∑s, p.W u s*x s)+p.b u) 0
def network {n} (p : Net n) (x : Vec n) (i : Fin n) := (∑u,p.V i u*hidden p x u)+p.c i
def loss {n} (p : Net n) (X Y : Fin 9 → Vec n) := ∑l,∑i,(network p (X l) i-Y l i)^2

def bad {n} (m : Mask n) := ∃X Y : Fin 9 → Vec n,
  (∀ε : ℝ,0<ε → ∃p : Net n, supports m p ∧ loss p X Y<ε) ∧
  (∀p : Net n, supports m p → 0<loss p X Y)

/-- The three input, two hidden and two output vertices of the witness.
The input and output directions of the mask are stored separately. -/
structure Roles (n : ℕ) where
  s : Fin n
  t : Fin n
  r : Fin n
  u : Fin n
  v : Fin n
  i : Fin n
  j : Fin n

def separate {n} (a : Roles n) := a.s≠a.t ∧ a.s≠a.r ∧ a.t≠a.r ∧ a.u≠a.v ∧ a.i≠a.j

def witness {n} (m : Mask n) (a : Roles n) :=
  (∀k,m.incoming a.u k=decide (k=a.s ∨ k=a.t)) ∧
  (∀k,m.incoming a.v k=decide (k=a.r)) ∧
  (∀k,m.outgoing a.i k=decide (k=a.u ∨ k=a.v)) ∧
  (∀k,m.outgoing a.j k=decide (k=a.u))

def data {n} (a : Roles n) (z : ℝ) (k : Fin n) :=
  if k=a.t then z^2 else if k=a.s ∨ k=a.r then z else 0
def target {n} (a : Roles n) (z : ℝ) (k : Fin n) := if k=a.i then z^2 else if k=a.j then z else 0

theorem sum_two {n} (f : Fin n → ℝ) {u v : Fin n} (ne : u≠v)
    (off : ∀k,k≠u → k≠v → f k=0) : (∑k,f k)=f u+f v := by
  classical
  rw [← sum_subset (show ({u,v} : Finset (Fin n)) ⊆ univ from subset_univ _) (by
    intro k _ h; apply off <;> intro e <;> simp [e] at h)]
  simp [ne]

def gate {n} (p : Net n) (a : Roles n) : Gate :=
  ⟨p.W a.u a.s,p.W a.u a.t,p.b a.u,p.W a.v a.r,p.b a.v,p.V a.i a.u,p.V a.i a.v,p.V a.j a.u,p.c a.i,p.c a.j⟩

theorem restriction {n} {m : Mask n} {a : Roles n} (sep : separate a) (w : witness m a)
    {p : Net n} (support : supports m p) (z : ℝ) :
    network p (data a z) a.i=result₁ (gate p a) z ∧ network p (data a z) a.j=result₂ (gate p a) z := by
  obtain ⟨st,sr,tr,uv,ij⟩ := sep
  obtain ⟨wu,wv,wi,wj⟩ := w
  have hu : hidden p (data a z) a.u=max (arg₁ (gate p a) z) 0 := by
    unfold hidden; rw [sum_two _ st (by intro k hs ht; rw [support.1 _ _ (by simp [wu,hs,ht]),zero_mul])]
    simp [arg₁,gate,data,st]
  have hv : hidden p (data a z) a.v=max (arg₂ (gate p a) z) 0 := by
    unfold hidden; rw [Finset.sum_eq_single a.r]
    · simp [arg₂,gate,data,tr.symm]
    · intro k _ ne; rw [support.1 _ _ (by simp [wv,ne]),zero_mul]
    · simp
  constructor
  · unfold network; rw [sum_two _ uv (by intro k hu hv; rw [support.2 _ _ (by simp [wi,hu,hv]),zero_mul]),hu,hv]; rfl
  · unfold network; rw [Finset.sum_eq_single a.u]
    · rw [hu]; rfl
    · intro k _ ne; rw [support.2 _ _ (by simp [wj,ne]),zero_mul]
    · simp

end
end SparseMasks

end

section

namespace SparseMasks
noncomputable section
open Finset Filter Topology

def approx {n} (a : Roles n) (h : ℝ) : Net n where
  W u k := if u=a.u then (if k=a.s then 1/h else if k=a.t then 1 else 0)
           else if u=a.v ∧ k=a.r then 1 else 0
  V i k := if i=a.i then (if k=a.u then 1 else if k=a.v then -(1/h) else 0)
           else if i=a.j ∧ k=a.u then h else 0
  b _ := 0
  c _ := 0

theorem approx_supported {n} {m : Mask n} {a : Roles n} (w : witness m a) (h : ℝ) :
    supports m (approx a h) := by
  obtain ⟨pu,pv,pi,pj⟩ := w
  constructor
  · intro u k off
    by_cases eu : u=a.u
    · subst u; simp [pu] at off; simp [approx,off]
    · by_cases ev : u=a.v
      · subst u; simp [pv] at off; simp [approx,eu,off]
      · simp [approx,eu,ev]
  · intro i k off
    by_cases ei : i=a.i
    · subst i; simp [pi] at off; simp [approx,off]
    · by_cases ej : i=a.j
      · subst i; simp [pj] at off; simp [approx,ei,off]
      · simp [approx,ei,ej]

theorem approx_value {n} {m : Mask n} {a : Roles n} (sep : separate a) (w : witness m a)
    {h z : ℝ} (hh : 0<h) (hz : 0≤z) (k : Fin n) :
    network (approx a h) (data a z) k=target a z k+if k=a.j then h*z^2 else 0 := by
  have r := restriction sep w (approx_supported w h) z
  obtain ⟨st,sr,tr,uv,ij⟩ := sep
  have e : 0 ≤ 1/h*z+z^2 := by positivity
  have ei : 0≤h⁻¹*z+z^2 := by positivity
  have l₁ : result₁ (gate (approx a h) a) z=z^2 := by
    simp [result₁,gate,arg₁,arg₂,approx,st.symm,uv.symm,ij.symm,max_eq_left e,max_eq_left ei,max_eq_left hz]
  have l₂ : result₂ (gate (approx a h) a) z=z+h*z^2 := by
    simp [result₂,gate,arg₁,approx,st.symm,uv.symm,ij.symm,max_eq_left e,max_eq_left ei]
    field_simp
  by_cases ki : k=a.i
  · subst k; simpa [target,ij] using r.1.trans l₁
  by_cases kj : k=a.j
  · subst k; simpa [target,ij.symm] using r.2.trans l₂
  · simp [network,approx,ki,kj,target]

theorem witness_bad {n} {m : Mask n} {a : Roles n} (sep : separate a) (w : witness m a) : bad m := by
  let X (l : Fin 9) := data a (sample l)
  let Y (l : Fin 9) := target a (sample l)
  refine ⟨X,Y,?_,?_⟩
  · intro ε he
    let err (h : ℝ) := ∑l : Fin 9,(h*(sample l)^2)^2
    have c : Continuous err := by unfold err; fun_prop
    have close : ∀ᶠ h in 𝓝 (0:ℝ), err h<ε := c.continuousAt.eventually (gt_mem_nhds (by simpa [err] using he))
    obtain ⟨h,he',hh⟩ := ((close.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and self_mem_nhdsWithin).exists
    refine ⟨approx a h,approx_supported w h,?_⟩
    have eq : loss (approx a h) X Y=err h := by
      unfold loss err; apply sum_congr rfl; intro l _
      apply (sum_eq_single a.j _ _).trans
      · simp [X,Y,approx_value sep w hh (sample_pos l).le]
      · intro k _ hk; simp [X,Y,approx_value sep w hh (sample_pos l).le,hk]
      · simp
    rwa [eq]
  · intro p support
    have nonneg : 0≤loss p X Y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    apply lt_of_le_of_ne nonneg; intro eq
    have all := (sum_eq_zero_iff_of_nonneg (fun (l : Fin 9) _ =>
      sum_nonneg (fun (i : Fin n) _ => sq_nonneg (network p (X l) i-Y l i)))).mp eq.symm
    have fit (l : Fin 9) (i : Fin n) : network p (X l) i=Y l i := by
      have e := (sum_eq_zero_iff_of_nonneg fun (k : Fin n) _ =>
        sq_nonneg (network p (X l) k-Y l k)).mp (all l (mem_univ l)) i (mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    apply sample_obstruction (gate p a)
    intro l; obtain ⟨e,f⟩ := restriction sep w support (sample l)
    rw [← e,← f]
    have ij := sep.2.2.2.2
    exact ⟨(fit l a.i).trans (by simp [Y,target]),(fit l a.j).trans (by simp [Y,target,ij.symm])⟩

end
end SparseMasks

end

section

namespace SparseMasks
noncomputable section
open Finset Filter Topology
variable {E I : Type*} [Fintype E] [DecidableEq E]

def factor (p : ℝ) (b : Bool) := if b then p else 1-p
def weight (p : E → ℝ) (ω : E → Bool) := ∏e,factor (p e) (ω e)
def expect (p : E → ℝ) (f : (E → Bool) → ℝ) := ∑ω,weight p ω*f ω
def ind (P : Prop) := @ite ℝ P (Classical.propDecidable P) 1 0
def probability (p : E → ℝ) (P : (E → Bool) → Prop) := expect p (fun ω => ind (P ω))

theorem valid_weight {p : E → ℝ} (valid : ∀e,0≤p e ∧ p e≤1) (ω : E → Bool) : 0≤weight p ω :=
  prod_nonneg fun e _ => by unfold factor; split <;> linarith [(valid e).1,(valid e).2]

theorem total_weight (p : E → ℝ) : (∑ω,weight p ω)=1 := by
  change (∑ω : E → Bool,∏e,factor (p e) (ω e))=1
  rw [← Fintype.prod_sum]
  simp [Fintype.sum_bool,factor]

theorem ind_and (P Q : Prop) : ind (P∧Q)=ind P*ind Q := by
  classical
  by_cases h:P <;> by_cases g:Q <;> simp [ind,h,g]

theorem ind_all (P : E → Prop) : ind (∀e,P e)=∏e,ind (P e) := by
  classical
  by_cases h : ∀e,P e
  · simp [ind,h]
  · obtain ⟨e,he⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ e) (show ind (P e)=0 by simp [ind,he])]
    simp [ind,h]

theorem cylinder (p : E → ℝ) (A : E → Bool → Prop) :
    probability p (fun ω => ∀e,A e (ω e))=∏e,∑b : Bool,factor (p e) b*ind (A e b) := by
  unfold probability expect weight
  simp_rw [ind_all,← prod_mul_distrib]
  symm; exact Fintype.prod_sum _

structure Patch (E : Type*) where
  on : Finset E
  test : Finset E

def allowed (s : Patch E) (e : E) (b : Bool) := e∈s.test → b=decide (e∈s.on)
def Patch.hit (s : Patch E) (ω : E → Bool) := ∀e,allowed s e (ω e)
def localWeight (s : Patch E) (p : E → ℝ) (e : E) := if e∈s.test then factor (p e) (decide (e∈s.on)) else 1

theorem patch_mass (p : E → ℝ) (s : Patch E) : probability p s.hit=∏e,localWeight s p e := by
  rw [show s.hit=(fun ω => ∀e,allowed s e (ω e)) from rfl,cylinder]
  apply prod_congr rfl; intro e _
  by_cases te : e∈s.test <;> by_cases on : e∈s.on <;>
    simp [Fintype.sum_bool,allowed,ind,localWeight,factor,te,on]

theorem mass_lower (s : Patch E) (inside : s.on⊆s.test) {p : E→ℝ} {lo q : ℝ}
    (valid : ∀e, lo≤p e ∧ q≤1-p e) (hlo : 0≤lo) (hq : 0≤q) :
    lo^s.on.card*q^(s.test \ s.on).card ≤ probability p s.hit := by
  classical
  rw [patch_mass]
  have eq : (∏e,localWeight s p e)=∏e∈s.test, localWeight s p e := by
    symm; apply prod_subset (subset_univ _) ; intro e _ ne; simp [localWeight,ne]
  rw [eq,← Finset.prod_sdiff inside]
  conv_rhs => rw [mul_comm]
  apply mul_le_mul
  · calc
      _ = ∏_e∈s.on,lo := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hlo) (fun e he => by simpa [localWeight,inside he,he,factor] using (valid e).1)
  · calc
      _ = ∏_e∈s.test \ s.on,q := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hq) (fun e he => by
        obtain ⟨et,en⟩ := mem_sdiff.mp he; simpa [localWeight,et,en,factor] using (valid e).2)
  · positivity
  · apply prod_nonneg; intro e he
    simpa [localWeight,inside he,he,factor] using hlo.trans (valid e).1

theorem intersection_bound (s t : Patch E) {p : E → ℝ} {q : ℝ}
    (valid : ∀e,0≤p e ∧ q≤1-p e) (hq : 0<q) (one : q≤1)
    (dis : Disjoint s.on t.on) (k : ℕ) (overlap : (s.test ∩ t.test).card≤k) :
    probability p (fun ω => s.hit ω ∧ t.hit ω) * q^k ≤ probability p s.hit*probability p t.hit := by
  classical
  let z (e : E) := ∑b : Bool,factor (p e) b*ind (allowed s e b ∧ allowed t e b)
  have mass : probability p (fun ω => s.hit ω ∧ t.hit ω)=∏e,z e := by
    rw [show (fun ω => s.hit ω ∧ t.hit ω)=(fun (ω : E → Bool) => ∀e,allowed s e (ω e) ∧ allowed t e (ω e)) by
      funext ω; exact propext forall_and.symm]
    exact cylinder p (fun e b => allowed s e b ∧ allowed t e b)
  have le (e : E) : z e * (if e∈s.test∩t.test then q else 1)≤localWeight s p e*localWeight t p e := by
    have pn := (valid e).1
    have pp := (valid e).2
    have excl : e∈s.on → e∉t.on := fun he => Finset.disjoint_left.mp dis he
    by_cases a:e∈s.on <;> by_cases b:e∈t.on <;> by_cases c:e∈s.test <;> by_cases d:e∈t.test <;>
      simp [z,allowed,localWeight,ind,Fintype.sum_bool,factor,a,b,c,d] at * <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr pp) (show 0≤1-p e by linarith)]
  have nz (e : E) : 0≤z e := sum_nonneg fun b _ => mul_nonneg
    (by cases b <;> simp [factor] <;> linarith [(valid e).1,(valid e).2]) (by unfold ind; split <;> norm_num)
  rw [mass,patch_mass,patch_mass,← prod_mul_distrib]
  calc
    _ ≤ (∏e,z e)*q^(s.test∩t.test).card := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.le one overlap) (prod_nonneg fun i _ => nz i)
    _ = ∏e,z e*(if e∈s.test∩t.test then q else 1) := by
      rw [prod_mul_distrib,Finset.prod_ite_mem_eq (s.test∩t.test) (fun _ => q)]; simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun e _ => mul_nonneg (nz e) (by split <;> positivity)) (fun e _ => le e)

theorem prob_nonneg {p : E→ℝ} (valid : ∀e,0≤p e ∧ p e≤1) (P : (E→Bool)→Prop) :
    0 ≤ probability p P := by
  apply sum_nonneg; intro ω _; apply mul_nonneg (valid_weight valid _)
  change 0 ≤ ind (P ω); unfold ind; split <;> norm_num

theorem prob_mono {p : E→ℝ} (valid : ∀e,0≤p e ∧ p e≤1) {P Q : (E→Bool)→Prop}
    (h : ∀ω,P ω → Q ω) : probability p P ≤ probability p Q := by
  apply sum_le_sum; intro ω _; apply mul_le_mul_of_nonneg_left _ (valid_weight valid ω)
  by_cases e : P ω <;> by_cases f : Q ω <;> simp_all [ind]

theorem prob_not (p : E→ℝ) (P : (E→Bool)→Prop) :
    probability p (fun ω => ¬P ω)=1-probability p P := by
  unfold probability expect; rw [← total_weight p,← sum_sub_distrib]
  apply sum_congr rfl; intro ω _; by_cases h : P ω <;> simp [ind,h]

theorem prob_false {p : E→ℝ} {P : (E→Bool)→Prop} (h : ∀ω,¬P ω) :
    probability p P=0 := by simp [probability,expect,ind,h]

variable [Fintype I] [DecidableEq I]

theorem pair_expectation (p : E → ℝ) (P : I → (E → Bool) → Prop) :
    expect p (fun ω => (∑i,ind (P i ω))^2) =
      ∑i,∑j,probability p (fun ω => P i ω ∧ P j ω) := by
  unfold probability expect
  simp_rw [pow_two,Finset.mul_sum,Finset.sum_mul,ind_and]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro ω _; ring

theorem first_expectation (p : E → ℝ) (P : I → (E → Bool) → Prop) :
    expect p (fun ω => ∑i,ind (P i ω))=∑i,probability p (P i) := by
  unfold probability expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

/-- The second-moment estimate bounds the probability that none of the witnesses
appears, allowing a uniform multiplicative error on distinct-pair probabilities. -/
theorem miss_bound (p : E → ℝ) (valid : ∀e,0≤p e ∧ p e≤1) (P : I → (E → Bool) → Prop)
    {C : ℝ} (C0 : 0≤C) (joint : ∀i j,i≠j →
      probability p (fun ω => P i ω ∧ P j ω) ≤ C*probability p (P i)*probability p (P j))
    (pos : 0<∑i, probability p (P i)) :
    probability p (fun ω => ¬∃i,P i ω) ≤ (∑i,probability p (P i))⁻¹+(C-1) := by
  classical
  let μ := ∑i,probability p (P i)
  let N (ω) := ∑i,ind (P i ω)
  have pm (i) : 0≤probability p (P i) := sum_nonneg fun ω _ =>
    mul_nonneg (valid_weight valid ω) (by change 0 ≤ ind (P i ω); unfold ind; split <;> norm_num)
  have sq : expect p (fun ω => (N ω)^2) ≤ μ+C*μ^2 := by
    rw [pair_expectation]
    calc
      _ ≤ ∑i,∑j,((if i=j then probability p (P i) else 0)+C*probability p (P i)*probability p (P j)) := by
        apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
        by_cases e : i=j
        · subst j; simp; exact mul_nonneg (mul_nonneg C0 (pm i)) (pm i)
        · simpa [e] using joint i j e
      _ = _ := by simp [μ,pow_two,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
  have loss : probability p (fun ω => ¬∃i,P i ω)*μ^2 ≤ expect p (fun ω => (N ω-μ)^2) := by
    unfold probability expect; rw [Finset.sum_mul]
    apply sum_le_sum; intro ω _
    by_cases h : ∃i,P i ω
    · simp [ind,h]; exact mul_nonneg (valid_weight valid _) (sq_nonneg _)
    · have z : N ω=0 := by simp [N,ind,not_exists.mp h]
      simp [ind,h,z]
  have variance : expect p (fun ω => (N ω-μ)^2)=expect p (fun ω => (N ω)^2)-μ^2 := by
    have first : expect p N=μ := first_expectation p P
    have total := total_weight p
    have e (ω) : weight p ω*(N ω-μ)^2=weight p ω*(N ω)^2-2*μ*(weight p ω*N ω)+μ^2*weight p ω := by ring
    unfold expect at first ⊢
    simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [first,total]; ring
  rw [variance] at loss
  have l : probability p (fun ω => ¬∃i,P i ω)*μ^2 ≤ μ+(C-1)*μ^2 := by linarith
  have pμ : 0<μ := pos
  have v := (le_div_iff₀ (sq_pos_of_pos pμ)).mpr l
  change _≤μ⁻¹+(C-1)
  convert v using 1 <;> field_simp [pμ.ne'] <;> ring

end
end SparseMasks

end

section

namespace SparseMasks
noncomputable section
open Finset

abbrev Edge (n : ℕ) := Bool × Fin n × Fin n
abbrev Lab (n : ℕ) := Fin 7 → Fin (n/7)

theorem slot_bound {n : ℕ} (r : Fin 7) (i : Fin (n/7)) : 7*i.val+r.val<n := calc
  7*i.val+r.val < 7*(i.val+1) := by simpa only [Nat.mul_add,Nat.mul_one] using Nat.add_lt_add_left r.isLt (7*i.val)
  _ ≤ 7*(n/7) := Nat.mul_le_mul_left 7 i.isLt
  _ ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n 7

/-- Separate candidate vertices by role. This leaves a constant fraction of
the possible embeddings and makes their intersections unambiguous. -/
def slot {n} (r : Fin 7) (i : Fin (n/7)) : Fin n :=
  ⟨7*i.val+r.val,slot_bound r i⟩

@[simp] theorem slot_eq {n} {r t : Fin 7} {a b : Fin (n/7)} :
    slot r a=slot t b ↔ r=t ∧ a=b := by
  constructor
  · intro h; have e := congrArg Fin.val h
    change 7*a.val+r.val=7*b.val+t.val at e
    constructor <;> apply Fin.ext <;> omega
  · rintro ⟨rfl,rfl⟩; rfl

def roles {n} (σ : Lab n) : Roles n :=
  ⟨slot 0 (σ 0),slot 1 (σ 1),slot 2 (σ 2),slot 3 (σ 3),slot 4 (σ 4),slot 5 (σ 5),slot 6 (σ 6)⟩
theorem separated {n} (σ : Lab n) : separate (roles σ) := by
  norm_num [separate,roles,slot_eq]

def src : Fin 6 → Fin 7 := ![3,3,4,5,5,6]
def dst : Fin 6 → Fin 7 := ![0,1,2,3,4,3]
def layer : Fin 6 → Bool := ![false,false,false,true,true,true]
def edge {n} (σ : Lab n) (e : Fin 6) : Edge n :=
  (layer e,slot (src e) (σ (src e)),slot (dst e) (σ (dst e)))

theorem edge_eq {n} {σ τ : Lab n} {i j : Fin 6} (eq : edge σ i=edge τ j) :
    i=j ∧ σ (src i)=τ (src j) ∧ σ (dst i)=τ (dst j) := by
  have r := slot_eq.mp (congrArg (fun e : Edge n => e.2.1) eq)
  have s := slot_eq.mp (congrArg (fun e : Edge n => e.2.2) eq)
  have inj : Function.Injective (fun k : Fin 6 => (src k,dst k)) := by decide
  exact ⟨inj (Prod.ext r.1 s.1),r.2,s.2⟩

def marked {n} (σ : Lab n) := univ.image (edge σ)
def touch {n} (σ : Lab n) := univ.filter (fun e : Edge n =>
  ∃ i : Fin 6,e.1=layer i ∧ (e.2.1=(edge σ i).2.1 ∨ e.2.2=(edge σ i).2.2))
def patch {n} (σ : Lab n) : Patch (Edge n) := ⟨marked σ,touch σ⟩

@[simp] theorem mem_marked {n} {σ : Lab n} {e : Edge n} :
    e∈marked σ ↔ ∃ i,edge σ i=e := by simp [marked]
@[simp] theorem mem_touch {n} {σ : Lab n} {e : Edge n} : e∈touch σ ↔
    ∃ i : Fin 6,e.1=layer i ∧ (e.2.1=(edge σ i).2.1 ∨ e.2.2=(edge σ i).2.2) := by simp [touch]
theorem inside {n} (σ : Lab n) : (patch σ).on⊆(patch σ).test := by
  intro e h; obtain ⟨i,rfl⟩ := mem_marked.mp h; exact mem_touch.mpr ⟨i,rfl,Or.inl rfl⟩
theorem card_marked {n} (σ : Lab n) : (marked σ).card=6 := by
  have inj : Function.Injective (edge σ) := fun _ _ h => (edge_eq h).1
  simp [marked,card_image_of_injective _ inj]

theorem card_touch {n} (σ : Lab n) : (touch σ).card≤12*n := by
  let extend (c : Fin 6 × Bool × Fin n) : Edge n := if c.2.1 then
    (layer c.1,(edge σ c.1).2.1,c.2.2) else (layer c.1,c.2.2,(edge σ c.1).2.2)
  have sub : touch σ⊆univ.image extend := by
    intro a h; rcases a with ⟨l,row,col⟩; obtain ⟨i,rfl,h|h⟩ := mem_touch.mp h
    · exact mem_image.mpr ⟨(i,true,col),mem_univ _,by simpa [extend] using h.symm⟩
    · exact mem_image.mpr ⟨(i,false,row),mem_univ _,by simpa [extend] using h.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp [Fintype.card_prod]; omega))

theorem disjoint_marked {n} {σ τ : Lab n} (d : ∀r,σ r≠τ r) : Disjoint (marked σ) (marked τ) := by
  apply disjoint_left.mpr; intro e hs ht
  obtain ⟨i,rfl⟩ := mem_marked.mp hs; obtain ⟨j,eq⟩ := mem_marked.mp ht
  obtain ⟨rfl,h,_⟩ := edge_eq eq; exact d _ h.symm

theorem overlap_bound {n} {σ τ : Lab n} (d : ∀r,σ r≠τ r) :
    ((touch σ) ∩ (touch τ)).card≤72 := by
  let cross (c : Bool × Fin 6 × Fin 6) : Edge n :=
    if c.1 then (layer c.2.1,(edge σ c.2.1).2.1,(edge τ c.2.2).2.2)
    else (layer c.2.1,(edge τ c.2.2).2.1,(edge σ c.2.1).2.2)
  have never (r t : Fin 7) : slot r (σ r)≠slot t (τ t) := by
    intro eq; obtain ⟨rfl,contra⟩ := slot_eq.mp eq; exact d _ contra
  have sub : touch σ ∩ touch τ ⊆ univ.image cross := by
    rintro ⟨l,row,col⟩ h; obtain ⟨s,t⟩ := mem_inter.mp h
    obtain ⟨i,li,ri|ci⟩ := mem_touch.mp s <;> obtain ⟨j,_,rj|cj⟩ := mem_touch.mp t
    · exact (never _ _ (ri.symm.trans rj)).elim
    · exact mem_image.mpr ⟨(true,i,j),mem_univ _,Prod.ext li.symm (Prod.ext ri.symm cj.symm)⟩
    · exact mem_image.mpr ⟨(false,i,j),mem_univ _,Prod.ext li.symm (Prod.ext rj.symm ci.symm)⟩
    · exact (never _ _ (ci.symm.trans cj)).elim
  exact (card_le_card sub).trans (card_image_le.trans (by decide))

theorem connected {n} {σ τ : Lab n} {ω : Edge n → Bool}
    (a : (patch σ).hit ω) (b : (patch τ).hit ω) (shared : ∃r,σ r=τ r) : σ=τ := by
  have traverse (i : Fin 6) (h : σ (src i)=τ (src i) ∨ σ (dst i)=τ (dst i)) :
      σ (src i)=τ (src i) ∧ σ (dst i)=τ (dst i) := by
    have mark : edge σ i∈marked σ := mem_marked.mpr ⟨i,rfl⟩
    have on := a _ (inside σ mark)
    have near : edge σ i∈touch τ := by
      apply mem_touch.mpr; refine ⟨i,rfl,?_⟩
      rcases h with h|h
      · exact Or.inl (slot_eq.mpr ⟨rfl,h⟩)
      · exact Or.inr (slot_eq.mpr ⟨rfl,h⟩)
    have both := b _ near
    change ω (edge σ i)=decide (edge σ i∈marked σ) at on
    change ω (edge σ i)=decide (edge σ i∈marked τ) at both
    rw [on,decide_eq_true mark] at both
    obtain ⟨j,eq⟩ := mem_marked.mp (of_decide_eq_true both.symm)
    obtain ⟨rfl,h⟩ := edge_eq eq.symm; exact h
  have H (i : Fin 6) : σ (src i)=τ (src i) ↔ σ (dst i)=τ (dst i) :=
    ⟨fun h => (traverse _ (Or.inl h)).2,fun h => (traverse _ (Or.inr h)).1⟩
  have a₀ := H 0; have a₁ := H 1; have a₂ := H 2
  have a₃ := H 3; have a₄ := H 4; have a₅ := H 5
  simp [src,dst] at a₀ a₁ a₂ a₃ a₄ a₅
  have reach (r : Fin 7) : σ r=τ r ↔ σ 3=τ 3 := by
    fin_cases r
    · exact a₀.symm
    · exact a₁.symm
    · exact a₂.symm.trans (a₄.symm.trans a₃)
    · exact Iff.rfl
    · exact a₄.symm.trans a₃
    · exact a₃
    · exact a₅
  obtain ⟨r,h⟩ := shared; funext k
  exact (reach k).mpr ((reach r).mp h)

def decode {n} (ω : Edge n → Bool) : Mask n :=
  ⟨fun r s => ω (false,r,s),fun r s => ω (true,r,s)⟩

theorem witness_from_component {n} {σ : Lab n} {ω : Edge n → Bool} (h : (patch σ).hit ω) :
    witness (decode ω) (roles σ) := by
  have row (i : Fin 6) (k : Fin n) :
      ω (layer i,(edge σ i).2.1,k)=decide ((layer i,(edge σ i).2.1,k)∈marked σ) :=
    h _ (mem_touch.mpr ⟨i,rfl,Or.inl rfl⟩)
  have marked_row (i : Fin 6) (k : Fin n) : (layer i,(edge σ i).2.1,k)∈marked σ ↔
      ∃j : Fin 6,layer j=layer i ∧ src j=src i ∧ k=slot (dst j) (σ (dst j)) := by
    rw [mem_marked]; apply exists_congr; intro j
    simp [edge,Prod.ext_iff,eq_comm]
    tauto
  refine ⟨?_,?_,?_,?_⟩ <;> intro k
  · have hr := row 0 k
    simp only [marked_row] at hr
    by_cases e0 : k=slot 0 (σ 0) <;> by_cases e1 : k=slot 1 (σ 1) <;>
      simpa [decode,roles,src,dst,layer,edge,Fin.exists_fin_succ,e0,e1] using hr
  · have hr := row 2 k
    simp only [marked_row] at hr
    by_cases e2 : k=slot 2 (σ 2) <;>
      simpa [decode,roles,src,dst,layer,edge,Fin.exists_fin_succ,e2] using hr
  · have hr := row 3 k
    simp only [marked_row] at hr
    by_cases e3 : k=slot 3 (σ 3) <;> by_cases e4 : k=slot 4 (σ 4) <;>
      simpa [decode,roles,src,dst,layer,edge,Fin.exists_fin_succ,e3,e4] using hr
  · have hr := row 5 k
    simp only [marked_row] at hr
    by_cases e3 : k=slot 3 (σ 3) <;>
      simpa [decode,roles,src,dst,layer,edge,Fin.exists_fin_succ,e3] using hr

end
end SparseMasks

end

section

namespace SparseMasks
noncomputable section
open Finset Filter Topology

/-- Edge probabilities for the two independent Bernoulli masks. The ensemble is
used for n larger than both fixed mean degrees. -/
def rates (a b : ℝ) (n : ℕ) (e : Edge n) := (if e.1 then b else a)/n
def unused (a b : ℝ) (n : ℕ) := 1-max a b/n
def mean (a b : ℝ) (n : ℕ) := ∑σ : Lab n,probability (rates a b n) (patch σ).hit

theorem rate_bounds {a b : ℝ} (a0 : 0<a) (b0 : 0<b) {n : ℕ} (large : max a b<n)
    (e : Edge n) : 0≤rates a b n e ∧ rates a b n e≤1 ∧
    min a b/n≤rates a b n e ∧ unused a b n≤1-rates a b n e := by
  have n0 : (0:ℝ)<n := lt_trans (lt_of_lt_of_le a0 (le_max_left a b)) large
  unfold rates unused
  cases e.1 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    refine ⟨by positivity,(div_le_one n0).mpr ?_,div_le_div_of_nonneg_right ?_ n0.le,?_⟩
  · exact (le_max_left _ _).trans large.le
  · exact min_le_left _ _
  · linarith [div_le_div_of_nonneg_right (le_max_left a b) n0.le]
  · exact (le_max_right _ _).trans large.le
  · exact min_le_right _ _
  · linarith [div_le_div_of_nonneg_right (le_max_right a b) n0.le]

theorem q_bounds {a b : ℝ} (a0 : 0<a) {n : ℕ} (large : max a b<n) :
    0<unused a b n ∧ unused a b n≤1 := by
  have m0 : 0<max a b := lt_of_lt_of_le a0 (le_max_left _ _)
  have n0 := lt_trans m0 large
  exact ⟨sub_pos.mpr ((div_lt_one n0).mpr large),sub_le_self _ (div_nonneg m0.le n0.le)⟩

theorem mean_lower {a b : ℝ} (a0 : 0<a) (b0 : 0<b) {n : ℕ} (large : max a b<n)
    (blocks : 14≤n) : (n:ℝ)*(min a b)^6/14^7*(unused a b n)^(12*n) ≤ mean a b n := by
  have n0 : (0:ℝ)<n := lt_trans (lt_of_lt_of_le a0 (le_max_left _ _)) large
  obtain ⟨q0,q1⟩ := q_bounds a0 large
  have lo : 0<min a b/n := div_pos (lt_min a0 b0) n0
  let q := unused a b n
  have single (σ : Lab n) : (min a b/n)^6*q^(12*n) ≤ probability (rates a b n) (patch σ).hit := by
    have size : ((patch σ).test \ (patch σ).on).card≤12*n :=
      (card_le_card sdiff_subset).trans (card_touch σ)
    calc
      _ ≤ (min a b/n)^6*q^((patch σ).test \ (patch σ).on).card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q0.le q1 size) (pow_nonneg lo.le _)
      _ = (min a b/n)^(patch σ).on.card*q^((patch σ).test \ (patch σ).on).card := by rw [show (patch σ).on.card=6 from card_marked σ]
      _ ≤ _ := mass_lower _ (inside σ) (fun e => (rate_bounds a0 b0 large e).2.2) lo.le q0.le
  have den : (n:ℝ)/14 ≤ (n/7:ℕ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<14)).mpr
    exact_mod_cast (show n≤n/7*14 by omega)
  have hcard : Fintype.card (Lab n)=(n/7)^7 := by simp [Lab,Fintype.card_fun]
  calc
    _ = ((n:ℝ)/14)^7*((min a b/n)^6*q^(12*n)) := by dsimp [q]; field_simp
    _ ≤ ((n/7:ℕ):ℝ)^7*((min a b/n)^6*q^(12*n)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) den _) (mul_nonneg (pow_nonneg lo.le _) (pow_nonneg q0.le _))
    _ = ∑_σ : Lab n,(min a b/n)^6*q^(12*n) := by simp [hcard]
    _ ≤ _ := sum_le_sum fun σ _ => single σ

theorem mean_diverges {a b : ℝ} (a0 : 0<a) (b0 : 0<b) :
    Tendsto (mean a b) atTop atTop := by
  have qt : Tendsto (fun n => (unused a b n)^(12*n)) atTop (𝓝 ((Real.exp (-(max a b)))^12)) := by
    simpa [unused,pow_mul,neg_div,sub_eq_add_neg,Nat.mul_comm] using (Real.tendsto_one_add_div_pow_exp (-(max a b))).pow 12
  have cp : 0<(min a b)^6/14^7*(Real.exp (-(max a b)))^12 := by positivity
  have ct : Tendsto (fun n => (min a b)^6/14^7*(unused a b n)^(12*n)) atTop
      (𝓝 ((min a b)^6/14^7*(Real.exp (-(max a b)))^12)) := tendsto_const_nhds.mul qt
  apply tendsto_atTop_mono' atTop _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_pos cp ct)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (max a b),eventually_ge_atTop 14] with n h bnd
  simpa [mul_div_assoc,mul_assoc] using mean_lower a0 b0 h bnd

theorem joint_control {a b : ℝ} (a0 : 0<a) (b0 : 0<b) {n : ℕ} (large : max a b<n)
    {σ τ : Lab n} (diff : σ≠τ) :
    probability (rates a b n) (fun ω => (patch σ).hit ω ∧ (patch τ).hit ω) ≤
      ((unused a b n)^72)⁻¹*probability (rates a b n) (patch σ).hit*probability (rates a b n) (patch τ).hit := by
  classical
  have valid (e : Edge n) := rate_bounds a0 b0 large e
  have q := q_bounds a0 large
  by_cases shared : ∃r,σ r=τ r
  · rw [prob_false (fun ω ⟨x,y⟩ => diff (connected x y shared))]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg q.1.le _)) (prob_nonneg (fun e => ⟨(valid e).1,(valid e).2.1⟩) _)) (prob_nonneg (fun e => ⟨(valid e).1,(valid e).2.1⟩) _)
  · have no := not_exists.mp shared
    have ub := intersection_bound (patch σ) (patch τ) (fun e => ⟨(valid e).1,(valid e).2.2.2⟩) q.1 q.2
      (disjoint_marked no) 72 (overlap_bound no)
    have h := (le_div_iff₀ (pow_pos q.1 72)).mpr ub
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h

/-- For fixed positive mean degrees in the two layers, the probability that
some nine-example squared-loss ReLU training problem has an unattained zero
infimum tends to one. Arbitrary supported weights and arbitrary biases are
allowed, and the training set may depend on the realized mask. -/
theorem nine_example_limit {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Tendsto (fun n => probability (rates a b n) (fun ω => bad (decode ω))) atTop (𝓝 1) := by
  let M := mean a b
  let q := unused a b
  have qlim : Tendsto q atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ => 1-max a b/n) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (max a b))
  have err : Tendsto (fun n => (M n)⁻¹+((q n)^72)⁻¹-1) atTop (𝓝 0) := by
    have w := (tendsto_inv_atTop_zero.comp (mean_diverges ha hb)).add ((qlim.pow 72).inv₀ (by norm_num))
    simpa [M] using w.sub (tendsto_const_nhds (x:=(1:ℝ)))
  have lb := (tendsto_const_nhds (x:=(1:ℝ))).sub err
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lb) tendsto_const_nhds
  · filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (max a b),(mean_diverges ha hb).eventually_gt_atTop 0] with n large mp
    let P (σ : Lab n) := (patch σ).hit
    have valid (e : Edge n) : 0≤rates a b n e ∧ rates a b n e≤1 := ⟨(rate_bounds ha hb large e).1,(rate_bounds ha hb large e).2.1⟩
    have ub := miss_bound (rates a b n) valid P (C:=((q n)^72)⁻¹)
      (inv_nonneg.mpr (pow_nonneg (q_bounds ha large).1.le _)) (fun _ _ h => joint_control ha hb large h) mp
    have lower := prob_mono valid (P:=fun ω => ∃σ,P σ ω) (Q:=fun ω => bad (decode ω))
      (fun _ ⟨σ,h⟩ => witness_bad (separated σ) (witness_from_component h))
    rw [prob_not] at ub
    change _ ≤ (M n)⁻¹+(((q n)^72)⁻¹-1) at ub
    change 1-((M n)⁻¹+((q n)^72)⁻¹-1) ≤ _
    linarith
  · filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (max a b)] with n large
    have nn := prob_nonneg (fun (e : Edge n) => ⟨(rate_bounds ha hb large e).1,(rate_bounds ha hb large e).2.1⟩)
      (fun ω => ¬bad (decode ω))
    rw [prob_not] at nn; linarith

end
end SparseMasks

end
