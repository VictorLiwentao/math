module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
namespace PrivateWitness
open scoped NNReal ENNReal

/-- A discrete probability law on a countable universe, represented by point masses. -/
structure Law where
  weight : Nat → ℝ≥0∞
  total : ∑' x, weight x = 1

instance : CoeFun Law (fun _ => Nat → ℝ≥0∞) := ⟨Law.weight⟩

def Law.support (p : Law) := {x | p x ≠ 0}

abbrev Rule := List Nat → Law

/-- Probability of an event in a discrete output law. -/
noncomputable def mass (p : Law) (E : Set Nat) : ℝ≥0∞ := by
  classical
  exact ∑' x, if x ∈ E then p x else 0

/-- Expectation after n further independent observations. Histories are newest first. -/
noncomputable def iid (p : Law) (f : List Nat → ℝ≥0∞) : Nat → List Nat → ℝ≥0∞
  | 0,h => f h
  | n+1,h => ∑' x, p x * iid p f n (x::h)

/-- Replace-one pure differential privacy with multiplicative budget k = exp ε. -/
def Private (G : Rule) (k : ℝ≥0) : Prop :=
  ∀ u v : List Nat, ∀ a b : Nat, ∀ E : Set Nat,
    mass (G (u ++ a::v)) E ≤ (k:ℝ≥0∞) * mass (G (u ++ b::v)) E

def Admissible (Ls : List (Set Nat)) (p : Law) : Prop :=
  (∃ L ∈ Ls, L ⊆ p.support) ∧ ∃ T : Finset Nat, (∀ x ∈ T, x ∉ p.support) ∧
    ∀ L ∈ Ls, ¬ L ⊆ p.support → ∃ x ∈ T, x ∈ L

/-- A geometric upper bound with a law-dependent multiplicative constant and base below one. -/
def Exponential (f : Nat → ℝ≥0∞) : Prop :=
  ∃ c r : ℝ≥0, r < 1 ∧ ∀ n, f n ≤ (c:ℝ≥0∞) * (r:ℝ≥0∞)^n

noncomputable def error (G : Rule) (p : Law) (n : Nat) : ℝ≥0∞ :=
  iid p (fun h => mass (G h) {x | x ∉ p.support ∨ x ∈ h}) n []

end PrivateWitness

end

@[expose] public section
namespace PrivateWitness
open scoped NNReal ENNReal

@[expose] noncomputable def output (G : Rule) (p : Law) (E : Set Nat) (n : Nat) :=
  iid p (fun h => mass (G h) E) n []

theorem mass_mono (p : Law) {E F : Set Nat} (sub : E ⊆ F) : mass p E ≤ mass p F := by
  classical
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ E
  · simp [hx,sub hx]
  · simp [hx]

@[simp] theorem mass_univ (p : Law) : mass p Set.univ = 1 := by simp [mass,p.total]
@[simp] theorem mass_empty (p : Law) : mass p ∅ = 0 := by simp [mass]
@[simp] theorem mass_singleton (p : Law) (x : Nat) : mass p {x} = p x := by simp [mass]

theorem mass_union (p : Law) (E F : Set Nat) : mass p (E ∪ F) ≤ mass p E + mass p F := by
  classical
  unfold mass
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases he : x ∈ E <;> by_cases hf : x ∈ F <;> simp [he,hf]

theorem mass_le_one (p : Law) (E : Set Nat) : mass p E ≤ 1 :=
  (mass_mono p (Set.subset_univ E)).trans_eq (mass_univ p)

theorem iid_const (p : Law) (c : ℝ≥0∞) (n h) : iid p (fun _ => c) n h = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [iid,ih,ENNReal.tsum_mul_right,p.total,one_mul]

theorem iid_add (p : Law) (f g : List Nat → ℝ≥0∞) (n h) :
    iid p (fun x => f x + g x) n h = iid p f n h + iid p g n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [iid,ih,mul_add,ENNReal.tsum_add]

theorem iid_scale (p : Law) (f : List Nat → ℝ≥0∞) (c) (n h) :
    iid p (fun x => c*f x) n h = c*iid p f n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [iid,ih]
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm ..

theorem iid_context (p : Law) {f g : List Nat → ℝ≥0∞} {u v : List Nat}
    (le : ∀ z : List Nat, f (z++u) ≤ g (z++v)) (n) : iid p f n u ≤ iid p g n v := by
  induction n generalizing u v with
  | zero => exact le []
  | succ n ih =>
    apply ENNReal.tsum_le_tsum
    intro x
    exact mul_le_mul_right (ih (fun z => by simpa [List.append_assoc] using le (z++[x]))) _

theorem iid_mono (p : Law) {f g : List Nat → ℝ≥0∞} (le : ∀ x, f x ≤ g x) (n h) :
    iid p f n h ≤ iid p g n h := iid_context p (fun _ => le _) n

theorem iid_private {G : Rule} {k : ℝ≥0} (priv : Private G k) (p : Law) (E : Set Nat)
    (n : Nat) (a b : Nat) (v : List Nat) :
    iid p (fun h => mass (G h) E) n (a::v) ≤ (k:ℝ≥0∞)*iid p (fun h => mass (G h) E) n (b::v) := by
  rw [← iid_scale]
  exact iid_context p (fun u => priv u v a b E) _

theorem exponential_mono {f g : Nat → ℝ≥0∞} (h : ∀ n, f n ≤ g n) :
    Exponential g → Exponential f := by
  rintro ⟨c,r,hr,H⟩
  exact ⟨c,r,hr,fun n => (h n).trans (H n)⟩

theorem exponential_add {f g : Nat → ℝ≥0∞} (hf : Exponential f) (hg : Exponential g) :
    Exponential (fun n => f n + g n) := by
  obtain ⟨c,r,hr,H⟩ := hf
  obtain ⟨d,s,hs,J⟩ := hg
  refine ⟨c+d,max r s,max_lt hr hs,fun n => ?_⟩
  simp only [ENNReal.coe_add,add_mul]
  apply add_le_add
  · exact (H n).trans (mul_le_mul_right (pow_le_pow_left' (ENNReal.coe_le_coe.mpr (le_max_left ..)) _) _)
  · exact (J n).trans (mul_le_mul_right (pow_le_pow_left' (ENNReal.coe_le_coe.mpr (le_max_right ..)) _) _)

theorem exp_union {G : Rule} {p : Law} {E F : Set Nat}
    (a : Exponential (output G p E)) (b : Exponential (output G p F)) :
    Exponential (output G p (E∪F)) := by
  apply exponential_mono _ (exponential_add a b)
  intro n
  unfold output
  rw [← iid_add]
  exact iid_mono _ (fun h => mass_union _ _ _) _ _

theorem exp_empty (G : Rule) (p : Law) : Exponential (output G p ∅) := by
  exact ⟨0,0,zero_lt_one,fun n => by simp [output,iid_const]⟩

theorem subevent {G : Rule} {p : Law} {E F : Set Nat} (h : E ⊆ F)
    (small : Exponential (output G p F)) : Exponential (output G p E) :=
  exponential_mono (fun n => iid_mono p (fun s => mass_mono (G s) h) n []) small

end PrivateWitness

end

@[expose] public section
namespace PrivateWitness
open scoped NNReal ENNReal
open Set Filter

/-- A full-support discrete law on any nonempty language, by normalizing geometric weights. -/
theorem supported {L : Set Nat} (hne : L.Nonempty) : ∃ p : Law, p.support = L := by
  classical
  let w (n : Nat) := if n ∈ L then ((1/2 : ℝ≥0∞)^n) else 0
  have nonzero : ∑' n, w n ≠ 0 := by
    obtain ⟨x,hx⟩ := hne
    intro hz
    have h := (ENNReal.tsum_eq_zero.mp hz) x
    simp [w,hx] at h
  have finite : ∑' n, w n ≠ ∞ := by
    have h : ∑' n, w n ≤ ∑' n : Nat, (1/2 : ℝ≥0∞)^n :=
      ENNReal.tsum_le_tsum (fun n => by by_cases hn : n ∈ L <;> simp [w,hn])
    exact ne_of_lt (lt_of_le_of_lt h (tsum_geometric_lt_top.mpr (by norm_num)))
  let p : Law := ⟨fun x => w x * (∑' i, w i)⁻¹, by
    rw [ENNReal.tsum_mul_right,ENNReal.mul_inv_cancel nonzero finite]⟩
  refine ⟨p,?_⟩
  ext x
  change w x * (∑' i, w i)⁻¹ ≠ 0 ↔ x ∈ L
  by_cases h : x ∈ L
  · exact ⟨fun _ => h, fun _ => mul_ne_zero (by simp [w,h]) (ENNReal.inv_ne_zero.mpr finite)⟩
  · simp [w,h]

private theorem partition (p : Law) (F : Finset Nat) : mass p F + mass p (F:Set Nat)ᶜ = 1 := by
  classical
  unfold mass
  rw [← ENNReal.tsum_add, ← p.total]
  exact tsum_congr (fun x => by by_cases hx : x ∈ F <;> simp [hx])

/-- Keep all old atoms in F, using the remaining mass for an entire new target. -/
private noncomputable def replaceTail (p q : Law) (F : Finset Nat) : Law := by
  classical
  let t := mass p (F:Set Nat)ᶜ
  refine ⟨fun x => (if x ∈ F then p x else 0) + t*q x, ?_⟩
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,q.total,mul_one]
  convert partition p F using 1
  unfold mass
  congr 1
  exact tsum_congr fun x => by by_cases hx : x ∈ F <;> simp [hx]

private theorem replace_apply (p q : Law) (F : Finset Nat) (x : Nat) :
    (replaceTail p q F) x = (if x ∈ F then p x else 0) + mass p (F:Set Nat)ᶜ*q x := by
  classical
  by_cases h : x ∈ F <;> simp [replaceTail,h]

private noncomputable def avg (p : Law) (g : Nat → ℝ≥0∞) := ∑' x, p x * g x

private theorem singleTransfer (p q : Law) (F : Finset Nat) (k : ℝ≥0∞) (g : Nat → ℝ≥0∞)
    (priv : ∀ x y, g x ≤ k*g y) :
    avg (replaceTail p q F) g ≤ (1 + mass p (F:Set Nat)ᶜ*k)*avg p g := by
  classical
  let t := mass p (F:Set Nat)ᶜ
  have each (x) : g x ≤ k*avg p g := by
    calc
      _ = ∑' y, p y * g x := by rw [ENNReal.tsum_mul_right,p.total,one_mul]
      _ ≤ ∑' y, p y * (k*g y) := ENNReal.tsum_le_tsum (fun y => mul_le_mul_right (priv x y) _)
      _ = _ := by unfold avg; rw [← ENNReal.tsum_mul_left]; exact tsum_congr (fun y => mul_left_comm ..)
  have hQ : avg q g ≤ k * avg p g := by
    calc
      _ ≤ ∑' y, q y * (k*avg p g) := ENNReal.tsum_le_tsum fun y => mul_le_mul_right (each y) _
      _ = _ := by rw [ENNReal.tsum_mul_right,q.total,one_mul]
  have trunc : (∑' y, (if y ∈ F then p y else 0)*g y) ≤ avg p g :=
    ENNReal.tsum_le_tsum (fun y => by by_cases hy : y ∈ F <;> simp [hy])
  unfold avg at *
  simp only [replace_apply]
  simp only [add_mul,ENNReal.tsum_add,one_mul,mul_assoc,ENNReal.tsum_mul_left]
  exact add_le_add trunc (mul_le_mul_right hQ _)

private theorem transfer {G : Rule} {k : ℝ≥0} (priv : Private G k) (p q : Law) (F : Finset Nat)
    (E : Set Nat) (n : Nat) (h : List Nat) :
    iid (replaceTail p q F) (fun h => mass (G h) E) n h ≤
      (1+mass p (F:Set Nat)ᶜ*(k:ℝ≥0∞))^n * iid p (fun h => mass (G h) E) n h := by
  let d := 1+mass p (F:Set Nat)ᶜ*(k:ℝ≥0∞)
  let f := fun h => mass (G h) E
  induction n generalizing h with
  | zero => simp [iid]
  | succ n ih =>
    let g := fun x => iid p f n (x::h)
    let q' := replaceTail p q F
    calc
      _ ≤ ∑' x, q' x * (d^n*g x) := ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih _) _
      _ = d^n * avg q' g := by unfold avg; rw [← ENNReal.tsum_mul_left]; exact tsum_congr (fun _ => mul_left_comm ..)
      _ ≤ d^n * (d * avg p g) := mul_le_mul_right (singleTransfer p q F k g (fun a b => iid_private priv p E n a b h)) _
      _ = _ := by change d^n*(d*avg p g) = d^(n+1)*avg p g; rw [pow_succ,mul_assoc]

private theorem tail_lt (p : Law) {δ : ℝ≥0} (hd : 0 < δ) :
    ∃ F : Finset Nat, mass p (F:Set Nat)ᶜ < (δ:ℝ≥0∞) := by
  classical
  have h := ENNReal.tendsto_tsum_compl_atTop_zero (p.total ▸ ENNReal.one_ne_top)
  obtain ⟨F,hF⟩ := (h.eventually_lt_const (show 0 < (δ:ℝ≥0∞) by exact_mod_cast hd)).exists
  refine ⟨F,?_⟩
  let S : Set Nat := (F:Set Nat)ᶜ
  change (∑' b : S, p ↑b) < (δ:ℝ≥0∞) at hF
  rw [tsum_subtype S (fun x => p x)] at hF
  exact hF

/-- Transfer an exponential output-event bound to a law whose support contains the
new language, with only finitely many atoms outside it. The loss per coordinate can
be made arbitrarily small by keeping sufficiently many old atoms. -/
theorem transferSupport {G : Rule} {k : ℝ≥0} (priv : Private G k) (p : Law)
    (infinite : p.support.Infinite) (L E : Set Nat) (nonempty : L.Nonempty)
    (small : Exponential (output G p E)) :
    ∃ q : Law, L ⊆ q.support ∧ (q.support \ L).Finite ∧ Exponential (output G q E) := by
  classical
  obtain ⟨c,r,hr,H⟩ := small
  obtain ⟨q,hq⟩ := supported nonempty
  have hrr : (r:ℝ) < 1 := by exact_mod_cast hr
  obtain ⟨v,hv,room⟩ := exists_pos_mul_lt (show 0 < 1-(r:ℝ) by linarith) ((k:ℝ)*(r:ℝ))
  let δ : ℝ≥0 := ⟨v,hv.le⟩
  obtain ⟨F,hF⟩ := tail_lt p (show 0 < δ from hv)
  let t := mass p (F:Set Nat)ᶜ
  have tpos : t ≠ 0 := by
    obtain ⟨x,hx,away⟩ := infinite.exists_notMem_finset F
    apply ne_of_gt
    calc
      0 < p x := pos_iff_ne_zero.mpr hx
      _ = mass p {x} := (mass_singleton ..).symm
      _ ≤ t := mass_mono _ (by simpa using away)
  refine ⟨replaceTail p q F,?_,?_,?_⟩
  · intro x hx
    change (replaceTail p q F) x ≠ 0
    rw [replace_apply]
    have hz : q x ≠ 0 := (show x ∈ q.support from hq ▸ hx)
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero tpos hz)) le_add_self)
  · apply F.finite_toSet.subset
    rintro x ⟨hx,notL⟩
    by_contra away
    have zero : q x = 0 := not_ne_iff.mp (show x ∉ q.support from hq ▸ notL)
    change (replaceTail p q F) x ≠ 0 at hx
    rw [replace_apply] at hx
    exact hx (by simp_all)
  · let b := 1+δ*k
    have rate : b*r < 1 := by
      change ((1+v*(k:ℝ))*(r:ℝ)) < 1
      linarith only [room]
    refine ⟨c,b*r,rate,fun n => ?_⟩
    have le : 1 + t*(k:ℝ≥0∞) ≤ (b:ℝ≥0∞) := by
      simp only [b,ENNReal.coe_add,ENNReal.coe_one,ENNReal.coe_mul]
      exact add_le_add_right (mul_le_mul_left hF.le _) _
    calc
      _ ≤ (1+t*(k:ℝ≥0∞))^n * output G p E n := transfer priv p q F E n []
      _ ≤ (b:ℝ≥0∞)^n * ((c:ℝ≥0∞)*(r:ℝ≥0∞)^n) := mul_le_mul' (pow_le_pow_left' le _) (H n)
      _ = _ := by simp only [ENNReal.coe_mul,mul_pow]; ac_rfl

end PrivateWitness

end

@[expose] public section
namespace PrivateWitness
open scoped NNReal ENNReal

/-- For any support atom, privacy compares its output probability to the error
when one of the data points is replaced by that same atom. -/
private theorem atom_cost {G : Rule} {k : ℝ≥0} (priv : Private G k) (p : Law)
    {x : Nat} (pos : x ∈ p.support) (n : Nat) :
    output G p {x} (n+1) ≤ ((k:ℝ≥0∞)*(p x)⁻¹) * error G p (n+1) := by
  let f := fun h => mass (G h) {x}
  let loss := fun h => mass (G h) {y | y ∉ p.support ∨ y ∈ h}
  have hterm : iid p f n [x] ≤ iid p loss n [x] := by
    apply iid_context
    intro u
    apply mass_mono
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact Or.inr (by simp)
  have finite : p x ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top (p.total ▸ ENNReal.one_ne_top) x
  have one : p x * iid p loss n [x] ≤ error G p (n+1) :=
    ENNReal.le_tsum (f := fun y => p y*iid p loss n [y]) x
  have div : iid p loss n [x] ≤ (p x)⁻¹*error G p (n+1) := by
    calc
      _ = (p x)⁻¹*(p x*iid p loss n [x]) := by rw [← mul_assoc,ENNReal.inv_mul_cancel pos finite,one_mul]
      _ ≤ _ := mul_le_mul_right one _
  calc
    _ ≤ ∑' y, p y * ((k:ℝ≥0∞)*iid p f n [x]) :=
      ENNReal.tsum_le_tsum (fun y => mul_le_mul_right (iid_private priv p {x} n y x []) _)
    _ = (k:ℝ≥0∞)*iid p f n [x] := by rw [ENNReal.tsum_mul_right,p.total,one_mul]
    _ ≤ (k:ℝ≥0∞)*((p x)⁻¹*error G p (n+1)) := mul_le_mul_right (hterm.trans div) _
    _ = _ := (mul_assoc ..).symm

private theorem exp_atom {G : Rule} {k : ℝ≥0} (priv : Private G k) (p : Law)
    (risk : Exponential (error G p)) (x : Nat) (hx : x ∈ p.support) :
    Exponential (output G p {x}) := by
  obtain ⟨c,r,hr,H⟩ := risk
  let d := (k:ℝ≥0∞)*(p x)⁻¹
  have df : d ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr hx)
  refine ⟨1+d.toNNReal*c,r,hr,fun n => ?_⟩
  cases n with
  | zero =>
    simp only [ENNReal.coe_add,ENNReal.coe_one,ENNReal.coe_mul,pow_zero,mul_one]
    exact (mass_le_one _ _).trans le_self_add
  | succ n =>
    have h := (atom_cost priv p hx n).trans (mul_le_mul_right (H (n+1)) d)
    rw [← mul_assoc] at h
    simp only [ENNReal.coe_add,ENNReal.coe_one,ENNReal.coe_mul,ENNReal.coe_toNNReal df]
    exact h.trans (mul_le_mul_left le_add_self _)

theorem exp_finite {G : Rule} {k : ℝ≥0} (priv : Private G k) (p : Law)
    (risk : Exponential (error G p)) {F : Set Nat} (finite : F.Finite) (sub : F ⊆ p.support) :
    Exponential (output G p F) := by
  classical
  induction F, finite using Set.Finite.induction_on with
  | empty => exact exp_empty _ _
  | @insert x s _ hs ih =>
    rw [Set.insert_eq]
    exact exp_union (exp_atom priv _ risk _ (sub (by simp)))
      (ih (fun _ h => sub (Set.mem_insert_of_mem _ h)))

theorem exp_outside {G : Rule} {k : ℝ≥0} (priv : Private G k) (p : Law)
    (risk : Exponential (error G p)) (L : Set Nat) (finite : (p.support \ L).Finite) :
    Exponential (output G p Lᶜ) := by
  have outside : Exponential (output G p p.supportᶜ) := by
    apply exponential_mono _ risk
    intro n
    apply iid_mono
    exact fun h => mass_mono _ (fun _ hx => Or.inl hx)
  apply subevent _ (exp_union outside (exp_finite priv p risk finite (fun _ h => h.1)))
  intro x hx
  by_cases pos : x ∈ p.support
  · exact Or.inr ⟨pos,hx⟩
  · exact Or.inl pos

theorem not_exp_univ (G : Rule) (p : Law) : ¬ Exponential (output G p Set.univ) := by
  rintro ⟨c,r,hr,H⟩
  have limit := Filter.Tendsto.const_mul (c:ℝ)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (r:ℝ) from r.property)
      (show (r:ℝ) < 1 by exact_mod_cast hr))
  rw [mul_zero] at limit
  obtain ⟨n,hn⟩ := (limit.eventually_lt_const (show (0:ℝ) < 1 by norm_num)).exists
  have h : (1:ℝ≥0∞) ≤ (c:ℝ≥0∞)*(r:ℝ≥0∞)^n := by simpa [output,iid_const] using H n
  have le : (1:ℝ) ≤ (c:ℝ)*(r:ℝ)^n := by exact_mod_cast h
  linarith

end PrivateWitness

end

@[expose] public section
namespace PrivateWitness
open scoped NNReal ENNReal

/-- Finite families always admit a finite negative witness once any member is in the support. -/
private theorem finite_witness (Ls : List (Set Nat)) (p : Law) :
    ∃ T : Finset Nat, (∀ x ∈ T, x ∉ p.support) ∧ ∀ L ∈ Ls, ¬ L ⊆ p.support → ∃ x ∈ T, x ∈ L := by
  classical
  induction Ls with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons L tl ih =>
    obtain ⟨T,out,hits⟩ := ih
    by_cases inside : L ⊆ p.support
    · refine ⟨T,out,?_⟩
      intro J h nsub
      rcases List.mem_cons.mp h with rfl|h
      · exact (nsub inside).elim
      · exact hits _ h nsub
    · obtain ⟨x,hL,hx⟩ := Set.not_subset.mp inside
      refine ⟨insert x T,?_,?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact hx
        · exact out _ ha
      · intro J hj nsub
        rcases List.mem_cons.mp hj with rfl|hj
        · exact ⟨x,Finset.mem_insert_self ..,hL⟩
        · obtain ⟨a,ha,hJ⟩ := hits J hj nsub
          exact ⟨a,Finset.mem_insert_of_mem ha,hJ⟩

/-- All points not belonging to every processed language. -/
private def bad (part : List (Set Nat)) : Set Nat := {x | ∃ L ∈ part, x ∉ L}

theorem common_infinite (Ls : List (Set Nat)) (ne : Ls ≠ []) (inf : ∀ L ∈ Ls, L.Infinite)
    {G : Rule} {k : ℝ≥0} (priv : Private G k)
    (success : ∀ p, Admissible Ls p → Exponential (error G p)) :
    {x | ∀ L ∈ Ls, x ∈ L}.Infinite := by
  classical
  obtain ⟨L0,h0⟩ := List.exists_mem_of_ne_nil Ls ne
  obtain ⟨p0,eq0⟩ := supported (inf L0 h0).nonempty
  let familyLaw (p : Law) := ∃ L ∈ Ls, L ⊆ p.support
  have process (part : List (Set Nat)) (sub : ∀ L ∈ part, L ∈ Ls) :
      ∃ p : Law, familyLaw p ∧ Exponential (output G p (bad part)) := by
    induction part with
    | nil =>
      exact ⟨p0,⟨L0,h0,eq0 ▸ Set.Subset.rfl⟩,by simpa [bad] using exp_empty G p0⟩
    | cons L tl ih =>
      obtain ⟨p,⟨J,hJ,jsub⟩,hold⟩ := ih (fun K hk => sub K (List.mem_cons_of_mem _ hk))
      have memL := sub L (List.mem_cons_self ..)
      obtain ⟨q,qs,finite,hq⟩ := transferSupport priv p ((inf J hJ).mono jsub) L (bad tl)
        (inf L memL).nonempty hold
      have hp := success q ⟨⟨L,memL,qs⟩,finite_witness _ _⟩
      refine ⟨q,⟨L,memL,qs⟩,?_⟩
      apply subevent _ (exp_union (exp_outside priv q hp L finite) hq)
      rintro x ⟨K,hk,notK⟩
      rcases List.mem_cons.mp hk with rfl|hk
      · exact Or.inl notK
      · exact Or.inr ⟨K,hk,notK⟩
  obtain ⟨p,⟨J,hJ,jsub⟩,out⟩ := process Ls (fun _ h => h)
  intro finite
  have hp := success p ⟨⟨J,hJ,jsub⟩,finite_witness _ _⟩
  have inner := exp_finite priv p hp finite (fun _ hx => jsub (hx J hJ))
  apply not_exp_univ G p
  apply subevent _ (exp_union inner out)
  intro x _
  by_cases hx : ∀ L ∈ Ls, x ∈ L
  · exact Or.inl hx
  · push Not at hx
    exact Or.inr hx

end PrivateWitness

end

@[expose] public section
namespace PrivateWitness
open scoped NNReal ENNReal

private theorem flat_total (F : Finset Nat) (a : ℝ≥0∞) :
    (∑' x : Nat, if x ∈ F then a else 0) = (F.card:ℝ≥0∞)*a := by
  rw [tsum_eq_sum (s := F) (fun x hx => by simp [hx])]
  simp

private noncomputable def flat (F : Finset Nat) (hne : F.card ≠ 0) : Law := by
  refine ⟨fun x => if x ∈ F then (F.card:ℝ≥0∞)⁻¹ else 0,?_⟩
  rw [flat_total,ENNReal.mul_inv_cancel (by exact_mod_cast hne) (by simp)]

private theorem iid_depth (p : Law) (f : List Nat → ℝ≥0∞) (b : Nat → ℝ≥0∞)
    (point : ∀ h, f h ≤ b h.length) (n : Nat) (h : List Nat) :
    iid p f n h ≤ b (n+h.length) := by
  induction n generalizing h with
  | zero => simpa [iid] using point h
  | succ n ih =>
    calc
      _ ≤ ∑' x, p x * b (n+(x::h).length) := ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ih _) _
      _ = _ := by simp only [List.length_cons,Nat.succ_add,Nat.add_succ,ENNReal.tsum_mul_right,p.total,one_mul]

/-- The rule samples uniformly from an appropriately large finite subset of the common
intersection. The number of observations is its only input. -/
theorem common_sampler (Ls : List (Set Nat)) (k : ℝ≥0) (budget : 1 ≤ k)
    (inf : {x | ∀ L ∈ Ls, x ∈ L}.Infinite) :
    ∃ G : Rule, Private G k ∧ ∀ p, Admissible Ls p → Exponential (error G p) := by
  classical
  let size (n : Nat) := (n+1)*2^n
  choose F sub card using fun n => inf.exists_subset_card_eq (size n)
  have pos (n) : (F n).card ≠ 0 := by rw [card]; simp [size]
  let G (h : List Nat) := flat (F h.length) (pos _)
  refine ⟨G,?_,?_⟩
  · intro u v a b E
    have same : G (u++a::v) = G (u++b::v) := by simp [G]
    rw [same]
    exact le_mul_of_one_le_left' (by exact_mod_cast budget)
  · rintro p ⟨⟨L,hL,inside⟩,_⟩
    let r : ℝ≥0 := 1/2
    have point (h : List Nat) : mass (G h) {x | x ∉ p.support ∨ x ∈ h} ≤ (r:ℝ≥0∞)^h.length := by
      let n := h.length
      let a := ((F n).card:ℝ≥0∞)⁻¹
      have subp : ∀ x ∈ F n, x ∈ p.support := fun x hx => inside (sub n hx L hL)
      have small : mass (G h) {x | x ∉ p.support ∨ x ∈ h} ≤
          ∑' x : Nat, if x ∈ h.toFinset then a else 0 := by
        apply ENNReal.tsum_le_tsum
        intro x
        simp only [Set.mem_ofPred_eq, G,flat]
        by_cases hx : x ∈ F n
        · simp [a,n] at hx ⊢
          simp [hx,subp x hx]
        · simp [a,n] at hx ⊢
          simp [hx]
      rw [flat_total] at small
      have hcard : h.toFinset.card ≤ n+1 := h.toFinset_card_le.trans (Nat.le_succ _)
      calc
        _ ≤ (h.toFinset.card:ℝ≥0∞)*a := small
        _ ≤ ((n+1:Nat):ℝ≥0∞)*a := mul_le_mul_left (by exact_mod_cast hcard) _
        _ = _ := by
          unfold a
          rw [card]
          simp only [size,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
          rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),← mul_assoc,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]
          simp [r,n,ENNReal.inv_pow]
    refine ⟨1,r,by norm_num [r],fun n => ?_⟩
    simpa [error] using iid_depth p _ (fun j => (r:ℝ≥0∞)^j) point n []

end PrivateWitness

end

@[expose] public section
namespace PrivateWitness
open scoped NNReal ENNReal

/-- A finite nonempty family admits pure private, exponentially accurate generation
at every admissible law exactly when its languages have infinite common intersection. -/
theorem finiteFamily (Ls : List (Set Nat)) (nonempty : Ls ≠ [])
    (infinite : ∀ L ∈ Ls, L.Infinite) (k : ℝ≥0) (budget : 1 < k) :
    (∃ G : Rule, Private G k ∧ ∀ p, Admissible Ls p → Exponential (error G p)) ↔
    {x | ∀ L ∈ Ls, x ∈ L}.Infinite := by
  constructor
  · rintro ⟨G,priv,success⟩
    exact common_infinite Ls nonempty infinite priv success
  · exact common_sampler Ls k budget.le

end PrivateWitness

end
