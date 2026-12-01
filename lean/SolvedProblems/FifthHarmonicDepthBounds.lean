module
public import SolvedProblems.FifthHarmonicDepthDeriv
@[expose] public section
noncomputable section
namespace FifthDisk
open Real Filter MeasureTheory Set
open scoped ENNReal Topology
theorem Controlled.add {f g : ℂ→ℝ} (hf : Controlled f) (hg : Controlled g) : Controlled (fun w => f w+g w) := by
  obtain ⟨hfc,A,hA,bf⟩ := hf;obtain ⟨hgc,D,hD,bg⟩ := hg
  exact ⟨hfc.add hgc,A+D,by positivity,fun w => (abs_add_le _ _).trans (by rw [add_mul];exact add_le_add (bf _) (bg _))⟩
theorem Controlled.const_mul {f : ℂ→ℝ} (hf : Controlled f) (c : ℝ) : Controlled (fun w => c*f w) := by
  obtain ⟨hfc,A,hA,bf⟩ := hf
  exact ⟨continuous_const.mul hfc,|c| * A,by positivity,fun w => by rw [abs_mul,mul_assoc];exact mul_le_mul_of_nonneg_left (bf w) (abs_nonneg _)⟩

def f₁ (w v : ℂ) := g₁ w v+eps*psi₁ w v
def f₂ (w v : ℂ) := g₂ w v+eps*psi₂ w v
theorem density_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => density (line z v u)) (f₁ (line z v t) v) t := by
  simp only [density_split];exact (gauss_deriv z v t).add ((psi_deriv z v t).const_mul eps)
theorem f₁_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => f₁ (line z v u) v) (f₂ (line z v t) v) t :=
  (gauss₁_deriv z v t).add ((psi₁_deriv z v t).const_mul eps)
theorem density_controls (v : ℂ) (hv : ‖v‖=1) : Controlled density ∧ Controlled (f₁ · v) ∧ Controlled (f₂ · v) := by
  obtain ⟨h₀,h₁,h₂,a₀,a₁,a₂⟩ := line_control v hv
  exact ⟨(funext density_split) ▸ (h₀.add (a₀.const_mul eps)),h₁.add (a₁.const_mul eps),h₂.add (a₂.const_mul eps)⟩

theorem B_expand {f g h k : ℂ→ℝ} (hf : Controlled f) (hg : Controlled g) (hh : Controlled h) (hk : Controlled k) (c : ℝ) (x : ℂ) :
    B (fun w => f w+c*h w) (fun w => g w+c*k w) x =
    B f g x+c*(B h g x+B f k x)+c^2*B h k x := by
  let A (p : ℂ × ℂ) := f (p.1+x)*g (p.2+x)
  let D (p : ℂ × ℂ) := h (p.1+x)*g (p.2+x)
  let E (p : ℂ × ℂ) := f (p.1+x)*k (p.2+x)
  let H (p : ℂ × ℂ) := h (p.1+x)*k (p.2+x)
  have iA := B_integrable (controlled_integrable hf) (controlled_integrable hg) x
  have iD := B_integrable (controlled_integrable hh) (controlled_integrable hg) x
  have iE := B_integrable (controlled_integrable hf) (controlled_integrable hk) x
  have iH := B_integrable (controlled_integrable hh) (controlled_integrable hk) x
  change IntegrableOn A _ at iA;change IntegrableOn D _ at iD;change IntegrableOn E _ at iE;change IntegrableOn H _ at iH
  have iMain : IntegrableOn (fun p => A p + c*(D p+E p)) (diskSet 0) := iA.add ((iD.add iE).const_mul c)
  have iCross : IntegrableOn (fun p => c*(D p+E p)) (diskSet 0) := (iD.add iE).const_mul c
  unfold B
  rw [setIntegral_congr_fun (disk_meas _) (g:=fun p => (A p + c*(D p+E p))+c^2*H p) (fun p _ => by dsimp [A,D,E,H];ring),
    integral_add iMain (iH.const_mul (c^2)),integral_add iA iCross,integral_const_mul,integral_const_mul,integral_add iD iE]

theorem depth_as_B (d : ℂ→ℝ) (hc : Controlled d) (hn : ∀ w,0≤d w) (x : ℂ) :
    depth (volume.withDensity (fun w => ENNReal.ofReal (d w))) x = B d d x := by
  have md := hc.1.measurable.ennreal_ofReal
  unfold depth Measure.real
  rw [prod_withDensity md md,withDensity_apply _ (disk_meas x),←Measure.volume_eq_prod ℂ ℂ]
  have hi : Integrable (fun p : ℂ × ℂ => d p.1*d p.2) := by
    rw [Measure.volume_eq_prod ℂ ℂ];exact (controlled_integrable hc).mul_prod (controlled_integrable hc)
  simp_rw [←ENNReal.ofReal_mul (hn _)]
  rw [←ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ (fun p => mul_nonneg (hn p.1) (hn p.2))),ENNReal.toReal_ofReal (show 0≤∫ p : ℂ × ℂ in diskSet x,d p.1*d p.2 from integral_nonneg (fun p => mul_nonneg (hn p.1) (hn p.2))),
    ←integral_indicator (disk_meas x)]
  let H := (diskSet x).indicator (fun p : ℂ × ℂ => d p.1*d p.2)
  change (∫ p, H p)=_
  letI : (volume : Measure (ℂ × ℂ)).IsAddRightInvariant := by rw [Measure.volume_eq_prod];infer_instance
  rw [←integral_add_right_eq_self H ((x,x):ℂ × ℂ)]
  unfold B;rw [←integral_indicator (disk_meas 0)]
  apply integral_congr_ae;apply ae_of_all;intro p
  have point : p+(x,x)∈diskSet x ↔ p∈diskSet 0 := by simp [diskSet]
  by_cases hm : p∈diskSet 0
  · simp [H,hm,point.mpr hm]
  · have hn : p+(x,x)∉diskSet x := fun h => hm (point.mp h)
    simp only [H,Set.indicator_of_notMem hn,Set.indicator_of_notMem hm]

theorem density_B (x : ℂ) : depth law x=B density density x :=
  depth_as_B _ (density_controls 1 (by simp)).1 (fun w => (density_pos w).le) _
theorem gaussian_B (x : ℂ) : depth baseLaw x=B gaussian gaussian x :=
  depth_as_B _ (line_control 1 (by simp)).1 (fun w => (gaussian_pos w).le) _

def firstB (f f' : ℂ→ℝ) (x : ℂ) := B f' f x+B f f' x
def secondB (f f' f'' : ℂ→ℝ) (x : ℂ) := B f'' f x + 2*B f' f' x + B f f'' x
theorem B_jet {f f' f'' : ℂ→ℝ} {v : ℂ} (h : Controlled f) (h' : Controlled f') (h'' : Controlled f'')
    (d : ∀ z t,HasDerivAt (fun s => f (line z v s)) (f' (line z v t)) t)
    (d' : ∀ z t,HasDerivAt (fun s => f' (line z v s)) (f'' (line z v t)) t) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s => B f f (line z v s)) (firstB f f' (line z v t)) t ∧
    HasDerivAt (fun s => firstB f f' (line z v s)) (secondB f f' f'' (line z v t)) t := by
  refine ⟨B_derivative h h h' h' d d z t,?_⟩
  convert (B_derivative h' h h'' h' d' d z t).add (B_derivative h h' h' h'' d d' z t) using 1
  · rfl
  · unfold secondB;ring
theorem norm_jet_integrals (v : ℂ) (hv : ‖v‖=1) :
    (∫ w,|gaussian w|)≤1 ∧ (∫ w,|g₁ w v|)≤4 ∧ (∫ w,|g₂ w v|)≤6 ∧
    (∫ w,|psi w|)≤1 ∧ (∫ w,|psi₁ w v|)≤8 ∧ (∫ w,|psi₂ w v|)≤80 := by
  have bd {h : ℂ→ℝ} {b c : ℝ} (hb : 0<b) (hh : ∀ w,|h w|≤c*kernel b w) :
      (∫ w,|h w|)≤c/(2*b) := by
    apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) ((kernel_integrable hb).const_mul c) (ae_of_all _ hh)).trans_eq
    rw [integral_const_mul,kernel_integral hb];ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp_rw [abs_of_pos (gaussian_pos _),←ker_gaussian,kernel_integral (by norm_num : (0:ℝ)<1/2)];norm_num
  · apply (bd (by norm_num : (0:ℝ)<1/4) (fun w => (gaussian_jet_bounds w v hv).1)).trans;norm_num
  · apply (bd (by norm_num : (0:ℝ)<1/4) (fun w => (gaussian_jet_bounds w v hv).2)).trans;norm_num
  · apply (bd (b:=1/2) (c:=1) (by norm_num) (fun w => by simpa only [ker_gaussian,one_mul] using (psi_jet_bounds w v hv).1)).trans;norm_num
  · apply (bd (b:=1/2) (c:=8) (by norm_num) (fun w => by simpa only [ker_gaussian,one_mul] using (psi_jet_bounds w v hv).2.1)).trans;norm_num
  · apply (bd (b:=1/2) (c:=80) (by norm_num) (fun w => by simpa only [ker_gaussian,one_mul] using (psi_jet_bounds w v hv).2.2)).trans;norm_num

theorem secondB_stability (v x : ℂ) (hv : ‖v‖=1) :
    secondB density (f₁ · v) (f₂ · v) x ≤ secondB gaussian (g₁ · v) (g₂ · v) x + 301/1000 := by
  obtain ⟨gc,g₁c,g₂c,pc,p₁c,p₂c⟩ := line_control v hv
  obtain ⟨g₀,g₁b,g₂b,p₀,p₁b,p₂b⟩ := norm_jet_integrals v hv
  have bd {a b : ℂ→ℝ} {A D : ℝ} (ac : Controlled a) (bc : Controlled b)
      (ha : (∫ w : ℂ,|a w|)≤A) (hb : (∫ w : ℂ,|b w|)≤D) : B a b x≤A*D := by
    exact (le_abs_self _).trans ((abs_B ac bc x).trans (mul_le_mul ha hb (integral_nonneg (fun _ => abs_nonneg _))
      ((integral_nonneg (fun _ => abs_nonneg _)).trans ha)))
  unfold secondB
  rw [funext density_split]
  unfold f₁ f₂
  rw [B_expand g₂c gc p₂c pc,B_expand g₁c g₁c p₁c p₁c,B_expand gc g₂c pc p₂c]
  have A := bd p₂c gc p₂b g₀
  have C := bd g₂c pc g₂b p₀
  have D := bd p₂c pc p₂b p₀
  have E := bd p₁c g₁c p₁b g₁b
  have H := bd g₁c p₁c g₁b p₁b
  have I := bd p₁c p₁c p₁b p₁b
  have J := bd pc g₂c p₀ g₂b
  have K := bd gc p₂c g₀ p₂b
  have L := bd pc p₂c p₀ p₂b
  unfold eps;linarith

theorem base_jets (v z : ℂ) (hv : ‖v‖=1) (t : ℝ) :
    secondB gaussian (g₁ · v) (g₂ · v) (line z v t) =
        (1/2)*((q₁ (line z v t) v/2)^2-1)*exp (-Complex.normSq (line z v t)/2) := by
  obtain ⟨a,b,c,_,_,_⟩ := line_control v hv
  let G (s : ℝ) := 1/2*exp (-Complex.normSq (line z v s)/2)
  let G' (s : ℝ) := (1/2)*(-(q₁ (line z v s) v)/2)*exp (-Complex.normSq (line z v s)/2)
  have der (s : ℝ) : HasDerivAt G (G' s) s := by
    convert ((((q_deriv z v s).neg.div_const 2).exp).const_mul (1/2)) using 1
    dsimp [G'];ring
  have dd : HasDerivAt G' ((1/2)*((q₁ (line z v t) v/2)^2-1)*exp (-Complex.normSq (line z v t)/2)) t := by
    convert ((((q₁_deriv z v t).neg.div_const 2).const_mul (1/2)).mul (((q_deriv z v t).neg.div_const 2).exp)) using 1
    simp only [Pi.neg_apply,q₂,hv];ring
  have jet (s : ℝ) := B_jet a b c (gauss_deriv · v ·) (gauss₁_deriv · v ·) z s
  have hit : (fun s => B gaussian gaussian (line z v s))=G := by
    funext s;rw [←gaussian_B,gaussian_depth]
  have first : (fun s => firstB gaussian (g₁ · v) (line z v s))=G' := by
    funext s;exact (((hit ▸ (jet s).1) : HasDerivAt G _ s).unique (der s))
  have d := (jet t).2
  rw [first] at d
  exact d.unique dd

theorem inner_negative {z v : ℂ} (hv : ‖v‖=1) {t : ℝ} (ht : ‖line z v t‖≤1/2) :
    secondB density (f₁ · v) (f₂ · v) (line z v t)<0 := by
  let w := line z v t
  have b := secondB_stability v (line z v t) hv
  rw [base_jets v z hv t] at b
  obtain ⟨_,_,_,hq,_⟩ := jet_polys w v hv
  have hs : (q₁ w v/2)^2≤1/4 := by
    have a : |q₁ w v/2|≤1/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];dsimp [w] at *;linarith
    have hh := pow_le_pow_left₀ (abs_nonneg _) a 2;norm_num [sq_abs] at hh ⊢;exact hh
  have ht₂ : Complex.normSq w≤1/4 := by
    rw [Complex.normSq_eq_norm_sq];have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2;norm_num at hh;exact hh
  have ex : 7/8≤exp (-Complex.normSq w/2) := by linarith [add_one_le_exp (-Complex.normSq w/2)]
  have prod := mul_le_mul_of_nonneg_right (show (q₁ w v/2)^2-1≤ -(3/4) by linarith) (exp_pos (-Complex.normSq w/2)).le
  change secondB density (f₁ · v) (f₂ · v) w≤(1/2)*((q₁ w v/2)^2-1)*exp (-Complex.normSq w/2)+301/1000 at b
  change secondB density (f₁ · v) (f₂ · v) w<0
  linarith
end FifthDisk
