module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace RieszOuterSphere
open Real Finset Set Filter
open scoped Topology

/-- The radial Euler factor (r d/dr + a). -/
def shifted (a : ℝ) (f : ℝ → ℝ) (r : ℝ) := r*deriv f r + a*f r

def factors (s : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n+1, f => shifted (s+2*n) (factors s n f)

def operator (s : ℝ) (k : ℕ) (f : ℝ → ℝ) := shifted 0 (factors s (k+1) f)
def multiplier (s q : ℝ) (k : ℕ) := q*∏ i ∈ range (k+1), (q+s+2*i)

private theorem differentiate_power {f : ℝ→ℝ} {a q r : ℝ} (hr : 0<r)
    (he : ∀ x>0, f x=a*x^q) : deriv f r = a*q*r^(q-1) := by
  have same : f =ᶠ[𝓝 r] (fun x => a*x^q) := by
    filter_upwards [lt_mem_nhds hr] with x hx using he x hx
  rw [same.deriv_eq]
  have h := ((Real.hasDerivAt_rpow_const (p:=q) (Or.inl hr.ne')).const_mul a).deriv
  simpa [mul_assoc] using h

private theorem factor_power (a q m : ℝ) (f : ℝ→ℝ) (he : ∀ x>0, f x=m*x^q) {r : ℝ} (hr : 0<r) :
    shifted a f r = (q+a)*m*r^q := by
  rw [shifted,differentiate_power hr he,he _ hr]
  have h : r^(q-1)*r = r^q := by
    rw [← Real.rpow_add_one hr.ne'];ring_nf
  linear_combination m*q*h

theorem operator_power (s q : ℝ) (k : ℕ) {r : ℝ} (hr : 0<r) :
    operator s k (fun x => x^q) r = multiplier s q k*r^q := by
  have aux (n : ℕ) (x : ℝ) (hx : 0<x) : factors s n (fun z => z^q) x =
      (∏ i∈range n,(q+s+2*i))*x^q := by
    induction n generalizing x with
    | zero => simp [factors]
    | succ n ih =>
      rw [factors,factor_power _ _ _ _ ih hx,Finset.prod_range_succ]
      ring
  rw [operator,factor_power _ _ _ _ (aux (k+1)) hr,multiplier]
  ring

def poch (a : ℝ) (j : ℕ) := ∏ i ∈ range j, (a+i)

/-- The radial expansion's coefficient at nonzero s. -/
def coefficient (s d u : ℝ) (j : ℕ) :=
  (poch (s/2) j / s) * poch (-u) j / (poch (d/2) j * j.factorial)

/-- The log coefficient after subtracting the pole. For j>0 the replacement
for (s/2)_j/s is (j−1)!/2. -/
def logCoefficient (d u : ℝ) (j : ℕ) :=
  (((j-1).factorial:ℝ)/2) * poch (-u) j / (poch (d/2) j * j.factorial)

private theorem poch_pos {a : ℝ} (ha : 0<a) (j : ℕ) : 0<poch a j :=
  Finset.prod_pos (fun i _ => by positivity)

private theorem signed_poch {u : ℝ} (hu : 0≤u) {j : ℕ} (hj : ⌈u⌉₊ ≤ j) :
    0 ≤ (-1 : ℝ)^⌈u⌉₊ * poch (-u) j := by
  let k := ⌈u⌉₊
  have uk : u ≤ k := Nat.le_ceil _
  have ku : (k:ℝ)<u+1 := Nat.ceil_lt_add_one hu
  have lead : (∏ i∈range k, (-u+(i:ℝ))) = (-1 : ℝ)^k * ∏ i∈range k,(u-(i:ℝ)) := by
    simp_rw [show ∀ i : ℕ, -u+(i:ℝ) = (-1)*(u-i) by intro i;ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have pos : 0≤∏ i∈range k,(u-(i:ℝ)) := Finset.prod_nonneg fun i hi => by
    have h : ((i+1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hi
    push_cast at h
    linarith
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hj
  have tail : 0≤∏ i∈range n, (-u+(k+i:ℕ)) := Finset.prod_nonneg fun i _ => by
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  change 0 ≤ (-1:ℝ)^k * (∏ i∈range j, (-u+(i:ℝ)))
  change j=k+n at hn
  rw [hn,Finset.prod_range_add,lead,← mul_assoc,← mul_assoc,← mul_pow]
  simpa using mul_nonneg pos tail

private theorem multiplier_small (s : ℝ) {k j : ℕ} (hj : j≤k) :
    multiplier s (-s-2*j) k=0 := by
  unfold multiplier
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : j < k+1)) (by ring :
    -s - 2*(j:ℝ)+s+2*j=0),mul_zero]

private theorem product_sign (s : ℝ) (hs : -2<s) {u : ℝ} (hu : 0≤u) {j : ℕ} (hj : ⌈u⌉₊<j) :
    0 ≤ poch (-u) j * multiplier s (-s-2*j) ⌈u⌉₊ := by
  let k := ⌈u⌉₊
  have hk : k<j := hj
  have he : multiplier s (-s-2*j) k =
      (-1 : ℝ)^k * ((s+2*j) * ∏ i∈range (k+1),(2*((j:ℝ)-i))) := by
    unfold multiplier
    simp_rw [show ∀ i : ℕ, -s-2*(j:ℝ)+s+2*i = (-1)*(2*(j-i)) by intro i;ring]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_range, pow_succ]
    ring
  have q : 0≤s+2*j := by
    have : (1:ℝ)≤j := by exact_mod_cast (by omega : 1≤j)
    linarith
  have p : 0≤∏ i∈range (k+1),(2*((j:ℝ)-i)) := Finset.prod_nonneg fun i hi => by
    have hj' : (i:ℝ) ≤ j := by exact_mod_cast ((Finset.mem_range.mp hi).trans_le (by omega : k+1≤j)).le
    linarith
  change 0 ≤ poch (-u) j * multiplier s (-s-2*j) k
  rw [he]
  have h := mul_nonneg (signed_poch hu hj.le) (mul_nonneg q p)
  convert h using 1; ring

private theorem poch_ratio {s : ℝ} (hs : -2<s) (sn : s ≠ 0) {j : ℕ} (hj : 0<j) :
    0<poch (s/2) j / s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold poch
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero,add_zero]
  have p : 0<∏ i∈range n, (s/2+(↑(i+1:ℕ):ℝ)) := Finset.prod_pos fun i _ => by
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  convert div_pos p (by norm_num : (0:ℝ)<2) using 1; field_simp

theorem exterior_coefficient_nonnegative {s d : ℝ} (hs : -2<s) (hd : 0<d) (sn : s≠0)
    (hu : 0≤(d-s-2)/2) (j : ℕ) :
    0 ≤ coefficient s d ((d-s-2)/2) j * multiplier s (-s-2*j) ⌈(d-s-2)/2⌉₊ := by
  let u := (d-s-2)/2
  by_cases h : j≤⌈u⌉₊
  · rw [multiplier_small s h,mul_zero]
  · have hj := lt_of_not_ge h
    have den := mul_pos (poch_pos (show 0<d/2 by linarith) j) (Nat.cast_pos.mpr j.factorial_pos : (0:ℝ)<j.factorial)
    have h' := div_nonneg (mul_nonneg (poch_ratio hs sn (by omega : 0<j)).le (product_sign s hs hu hj)) den.le
    convert h' using 1; unfold coefficient; ring

theorem logarithmic_coefficient_nonnegative {d : ℝ} (hd : 2<d) (j : ℕ) :
    0 ≤ logCoefficient d ((d-2)/2) j * multiplier 0 (-2*j) ⌈(d-2)/2⌉₊ := by
  let u := (d-2)/2
  by_cases h : j≤⌈u⌉₊
  · simpa using (show 0≤logCoefficient d u j * multiplier 0 (-0-2*j) ⌈u⌉₊ by rw [multiplier_small 0 h,mul_zero])
  · have hj := lt_of_not_ge h
    have z := product_sign 0 (by norm_num) (show 0≤u by dsimp [u];linarith) hj
    have den := mul_pos (poch_pos (show 0<d/2 by linarith) j) (Nat.cast_pos.mpr j.factorial_pos : (0:ℝ)<j.factorial)
    have h' := div_nonneg (mul_nonneg (show 0≤((j-1).factorial:ℝ)/2 by positivity) z) den.le
    simp only [neg_zero, zero_sub, ← neg_mul] at h'
    convert h' using 1; unfold logCoefficient; ring


private def approachingZeros (R : ℝ) (f : ℝ→ℝ) := ∀ a<R, ∃ r∈Ioo a R, f r=0

private theorem zeros_shift {L R H a : ℝ} {f : ℝ→ℝ} (hL : 0≤L) (hR : L<R) (hH : R<H)
    (hc : ContDiffOn ℝ 1 f (Ioo L H)) (hz : approachingZeros R f) :
    approachingZeros R (shifted a f) := by
  intro b hb
  obtain ⟨x,hx,ex⟩ := hz (max b L) (max_lt hb hR)
  obtain ⟨y,hy,ey⟩ := hz x hx.2
  have xl : L<x := (le_max_right b L).trans_lt hx.1
  have xb : b<x := (le_max_left b L).trans_lt hx.1
  let g := fun r : ℝ => r^a*f r
  have rg {r : ℝ} (hr : r∈Icc x y) : r∈Ioo L H :=
    ⟨xl.trans_le hr.1,hr.2.trans_lt (hy.2.trans hH)⟩
  have derivG {r : ℝ} (hr : r∈Ioo L H) : HasDerivAt g
      (a*r^(a-1)*f r+r^a*deriv f r) r := by
    have hd := (hc.differentiableOn one_ne_zero (x := r) hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
    exact (Real.hasDerivAt_rpow_const (Or.inl ((hL.trans_lt hr.1).ne'))).mul hd.hasDerivAt
  have cg : ContinuousOn g (Icc x y) := fun r hr => (derivG (rg hr)).continuousAt.continuousWithinAt
  have boundary : g x = g y := by simp [g,ex,ey]
  obtain ⟨z,hz',ez⟩ := exists_deriv_eq_zero hy.1 cg boundary
  have zi := rg (Ioo_subset_Icc_self hz')
  have zp := hL.trans_lt zi.1
  rw [(derivG zi).deriv] at ez
  have powid : z^(a-1)*z=z^a := by rw [← Real.rpow_add_one zp.ne'];ring_nf
  have factor : z^(a-1)*shifted a f z=0 := by
    unfold shifted
    linear_combination ez + (deriv f z)*powid
  exact ⟨z, ⟨xb.trans hz'.1,hz'.2.trans hy.2⟩,
    (mul_eq_zero.mp factor).resolve_left (Real.rpow_pos_of_pos zp _).ne'⟩

/-- The regularity and exterior differential inequality used in the
manuscript force an isolated positive outer atom of a radial measure.
The hypotheses here are the intermediate analytic conditions on the contact
potential, and the statement permits arbitrary finite Borel radius measures. -/
theorem separation_from_exterior {s L R H δ : ℝ} (k : ℕ) (μ : MeasureTheory.Measure ℝ)
    (f : ℝ→ℝ) (hL : 0≤L) (hR : L<R) (hH : R<H) (hp : 0<δ)
    (smooth : ContDiffOn ℝ (k+2:ℕ) f (Ioo L H)) (hm : R∈μ.support)
    (outer : ∀ r∈μ.support, r≤R) (contact : ∀ r∈μ.support, r∈Ioo L H → f r=0)
    (exterior : ∀ r∈Ioo R H, δ ≤ operator s k f r) :
    (∃ a<R, Disjoint (Ioo a R) μ.support) ∧ 0<μ {R} := by
  have regular (n m : ℕ) (h : n+m≤k+2) : ContDiffOn ℝ m (factors s n f) (Ioo L H) := by
    induction n generalizing m with
    | zero => exact smooth.of_le (by exact_mod_cast (by omega : m≤k+2))
    | succ n ih =>
      have hd := (ih (m+1) (by omega)).deriv_of_isOpen isOpen_Ioo (m:=m) (by norm_cast)
      exact (contDiffOn_id.mul hd).add (contDiffOn_const.mul (ih m (by omega)))
  have hres := regular (k+1) 1 (by omega)
  have opreg : ContinuousOn (operator s k f) (Ioo L H) := by
    have hd := (hres.deriv_of_isOpen isOpen_Ioo (m:=0) (by norm_num)).continuousOn
    exact (continuousOn_id.mul hd).add (continuousOn_const.mul hres.continuousOn)
  have hmem : R ∈ Ioo L H := ⟨hR,hH⟩
  have opcont := opreg.continuousAt (isOpen_Ioo.mem_nhds hmem)
  have hrLim : δ ≤ operator s k f R := by
    apply le_of_tendsto_of_tendsto (b:=𝓝[>] R) tendsto_const_nhds (opcont.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT hH] with r hr using exterior r hr
  have gap : ∃ a<R, Disjoint (Ioo a R) μ.support := by
    by_contra! bad
    have start : approachingZeros R f := by
      intro b hb
      obtain ⟨x,hx,mx⟩ := Set.not_disjoint_iff.mp (bad (max b L) (max_lt hb hR))
      exact ⟨x,⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩,
        contact x mx ⟨(le_max_right _ _).trans_lt hx.1,hx.2.trans hH⟩⟩
    have recur (n : ℕ) (hn : n≤k+1) : approachingZeros R (factors s n f) := by
      induction n with
      | zero => exact start
      | succ n ih => exact zeros_shift hL hR hH (regular n 1 (by omega)) (ih (by omega))
    have last := zeros_shift (a:=0) hL hR hH hres (recur (k+1) le_rfl)
    have pos := opcont.eventually (lt_mem_nhds (hp.trans_le hrLim))
    obtain ⟨a,ha,inc⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (pos.filter_mono nhdsWithin_le_nhds)
    obtain ⟨x,hx,ex⟩ := last a ha
    exact (ne_of_gt (inc hx)) ex
  refine ⟨gap,?_⟩
  obtain ⟨a,ha,dis⟩ := gap
  have mb := (MeasureTheory.Measure.mem_support_iff_forall R).mp hm (Ioo a (R+1))
    (Ioo_mem_nhds ha (by linarith))
  apply mb.trans_le
  apply MeasureTheory.measure_mono_ae
  filter_upwards [MeasureTheory.Measure.support_mem_ae (μ:=μ)] with x hx (hxr : x∈Ioo a (R+1))
  apply Set.mem_singleton_iff.mpr
  apply (outer x hx).lt_or_eq.elim _ id
  intro h
  exact False.elim (Set.disjoint_left.mp dis ⟨hxr.1,h⟩ hx)

/-- Both real-power and logarithmic coefficients in the exterior kernel. -/
def radialCoefficient (s d : ℝ) (j : ℕ) :=
  if s=0 then logCoefficient d ((d-2)/2) j else coefficient s d ((d-s-2)/2) j

/-- Isolation and positive mass follow from the radial contact equations and the
termwise differentiated exterior spherical expansion. Every coefficient sign and
the uniform lower bound supplied by the confining field are derived. -/
theorem separation_from_expansion {s d α γ L R H : ℝ} (μ : MeasureTheory.Measure ℝ)
    (f : ℝ→ℝ) (m : ℕ → ℝ) (mpos : ∀ j, 0 ≤ m j) (hs : -2<s) (hd : s<d-5)
    (ha : 0<α) (has : 0<α+s) (hg : 0<γ) (hL : 0≤L) (hR : L<R) (hH : R<H)
    (smooth : ContDiffOn ℝ (⌈(d-s-2)/2⌉₊+2:ℕ) f (Ioo L H))
    (hm : R∈μ.support) (outer : ∀ r∈μ.support, r≤R)
    (contact : ∀ r∈μ.support, r∈Ioo L H → f r=0)
    (series : ∀ r∈Ioo R H,
      operator s ⌈(d-s-2)/2⌉₊ f r =
        γ*multiplier s α ⌈(d-s-2)/2⌉₊*r^α +
          ∑' j : ℕ, radialCoefficient s d j * multiplier s (-s-2*j) ⌈(d-s-2)/2⌉₊ *
            m j * r^(-s-2*j)) :
    (∃ a<R, Disjoint (Ioo a R) μ.support) ∧ 0<μ {R} := by
  let k := ⌈(d-s-2)/2⌉₊
  have rp : 0<R := hL.trans_lt hR
  have coeffPos (j : ℕ) : 0 ≤ radialCoefficient s d j * multiplier s (-s-2*j) k := by
    by_cases hz : s=0
    · subst s
      simpa [radialCoefficient,k] using logarithmic_coefficient_nonnegative (by linarith : 2<d) j
    · simpa [radialCoefficient,hz,k] using exterior_coefficient_nonnegative hs (by linarith : 0<d)
        hz (by linarith) j
  have fieldPos : 0 < γ * multiplier s α k := by
    apply mul_pos hg
    apply mul_pos ha
    exact Finset.prod_pos (fun i _ => by linarith [Nat.cast_nonneg (α:=ℝ) i])
  apply separation_from_exterior k μ f hL hR hH
    (mul_pos fieldPos (Real.rpow_pos_of_pos rp α)) smooth hm outer contact
  intro r hr
  rw [series r hr]
  apply le_add_of_le_of_nonneg
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow rp.le hr.1.le ha.le) fieldPos.le
  · apply tsum_nonneg
    intro j
    exact mul_nonneg (mul_nonneg (coeffPos j) (mpos _)) (Real.rpow_nonneg (rp.trans hr.1).le _)

end RieszOuterSphere
