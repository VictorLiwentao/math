module

public import SolvedProblems.MadimanCuts
public import SolvedProblems.MadimanProfiles

@[expose] public section
noncomputable section
namespace RectangleMagnitude
open FirstMagnitude Real Finset

/-- The ordinary ℓp norm on the two real coordinates of the plane. -/
def lpNorm (p : ℝ) (z : ℂ) := (|z.re|^p+|z.im|^p)^(1/p)
def largest (z : ℂ) := max |z.re| |z.im|
def smallest (z : ℂ) := min |z.re| |z.im|
def aspect (z : ℂ) := smallest z/largest z

theorem aspect_bounds (z : ℂ) : aspect z∈Set.Icc 0 1 := by
  have hL : 0≤largest z := (abs_nonneg _).trans (le_max_left ..)
  have hs : 0≤smallest z := le_min (abs_nonneg _) (abs_nonneg _)
  have hl : smallest z≤largest z := (min_le_left ..).trans (le_max_left ..)
  refine ⟨div_nonneg hs hL,?_⟩
  rcases hL.eq_or_lt with h|h
  · simp [aspect,h.symm]
  · exact (div_le_one h).mpr hl

theorem lp_factor {p : ℝ} (hp : 0<p) (z : ℂ) : lpNorm p z=largest z*profile p (aspect z) := by
  let a:=largest z
  let b:=smallest z
  have ha : 0≤a := (abs_nonneg _).trans (le_max_left ..)
  have hb : 0≤b := le_min (abs_nonneg _) (abs_nonneg _)
  have hba : b≤a := (min_le_left ..).trans (le_max_left ..)
  have ab : |z.re|^p+|z.im|^p=a^p+b^p := by
    rcases le_total |z.re| |z.im| with h|h <;> simp [a,b,largest,smallest,max_eq_right h,max_eq_left h,min_eq_left h,min_eq_right h,add_comm]
  change (|z.re|^p+|z.im|^p)^(1/p)=a*(1+(b/a)^p)^(1/p)
  rw [ab]
  rcases ha.eq_or_lt with h|h
  · have b0 : b=0 := by linarith
    simp [←h,b0,Real.zero_rpow hp.ne',Real.zero_rpow (inv_ne_zero hp.ne')]
  · have powpos:=Real.rpow_pos_of_pos h p
    rw [show a^p+b^p=a^p*(1+(b/a)^p) by rw [Real.div_rpow hb ha];field_simp [powpos.ne']]
    rw [Real.mul_rpow powpos.le (by positivity),←Real.rpow_mul ha]
    simp [hp.ne']

theorem lp_two (z : ℂ) : lpNorm 2 z=‖z‖ := by
  rw [lpNorm,Complex.norm_eq_sqrt_sq_add_sq,Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

theorem cut_factor {t : ℝ} (ht : t∈Set.Icc 0 1) (z : ℂ) :
    symCut t z=largest z*(1+max (aspect z) t) := by
  have aux (a b : ℝ) (hb : 0≤b) (hba : b≤a) : max a (t*b)+max b (t*a)=a*(1+max (b/a) t) := by
    have ha:=hb.trans hba
    rw [max_eq_left (show t*b≤a by linarith only [hba,mul_le_mul_of_nonneg_right ht.2 hb]),
      mul_add,mul_one,mul_max_of_nonneg _ _ ha]
    rcases ha.eq_or_lt with h|h
    · have b0 : b=0 := by linarith
      simp [←h,b0]
    · rw [mul_div_cancel₀ _ h.ne',mul_comm a t]
  rcases le_total |z.re| |z.im| with h|h
  · simpa [symCut,oneCut,largest,smallest,aspect,max_eq_right h,min_eq_left h,add_comm] using aux _ _ (abs_nonneg _) h
  · simpa [symCut,oneCut,largest,smallest,aspect,max_eq_left h,min_eq_right h] using aux _ _ (abs_nonneg _) h

theorem kernel_factor {c : Mixture} (hc : supported c 1) (z : ℂ) :
    kernelMix c z=largest z*mix c (aspect z) := by
  induction c with
  | nil => simp [kernelMix,mix]
  | cons t l ih =>
    have ht:=hc t (List.mem_cons_self ..)
    have hl:=ih (fun v hv=>hc v (List.mem_cons_of_mem _ hv))
    change t.1*symCut t.2 z+kernelMix l z=largest z*(t.1*(1+max (aspect z) t.2)+mix l (aspect z))
    rw [hl,cut_factor ht.2];ring

theorem lp_gap {p : ℝ} (hp : 1<p) (hp' : p≤2) {n : ℕ} (z : Fin n→ℂ) (w : Fin n→ℝ)
    (hz : ∀ i,z i∈rect 1 1) :
    energy (fun i j=>lpNorm p (z i-z j)) w≤(2-coefficient p/48)*(∑i,w i)^2 := by
  classical
  let T : Finset ℝ := insert 0 (univ.image fun q : Fin n×Fin n => aspect (z q.1-z q.2))
  have hT (x) (h : x∈T) : x∈Set.Icc 0 1 := by
    rcases mem_insert.mp h with rfl|hx
    · exact ⟨le_rfl,zero_le_one⟩
    · rcases mem_image.mp hx with ⟨q,_,rfl⟩;exact aspect_bounds _
  let f:=residual p
  have cv:=residual_convex hp hp'
  have mo:=residual_mono hp hp'
  have e1:= (residual_endpoints hp).2
  have fzero : f 0=1-coefficient p := by
    simp [f,residual,profile,Real.zero_rpow (by linarith : p≠0)]
  have fpos : 0≤f 1/2 := by
    have low:=mo (show 0∈Set.Icc (0:ℝ) 1 by simp) (show 1∈Set.Icc (0:ℝ) 1 by simp) zero_le_one
    change f 0≤f 1 at low;rw [fzero] at low;dsimp [coefficient] at low;linarith
  have domain (x : ℝ) (hx : x∈T.erase 1) : x∈Set.Ico 0 1 :=
    ⟨(hT _ (mem_of_mem_erase hx)).1,lt_of_le_of_ne (hT _ (mem_of_mem_erase hx)).2 (ne_of_mem_erase hx)⟩
  have sec (x : ℝ) (hx : x∈T.erase 1) : (f 1-f x)/(1-x)≤f 1/2 := by
    have v:=cv.slope_le_of_hasDerivAt (hT _ (mem_of_mem_erase hx)) (by simp) (domain x hx).2 e1
    simpa only [slope_def_field] using v
  obtain ⟨c,hc,hm,hvals⟩:=finite_mix cv mo (T.erase 1) (u:=1) (L:=f 1/2) (by simp) fpos domain sec
  have val {x} (hx : x∈T) : f x=mix c x := by
    have inT : x∈insert 1 (T.erase 1) := by
      by_cases h:x=1
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨h,hx⟩)
    have v:=hvals x inT
    change f x=f 1-f 1/2*(1+1)+mix c x at v
    linarith only [v]
  have matchD (i j) : lpNorm p (z i-z j)=coefficient p*dist (z i) (z j)+kernelMix c (z i-z j) := by
    let y:=z i-z j
    have hr : aspect y∈T := mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
    have q:=val hr
    change profile p (aspect y)-coefficient p*profile 2 (aspect y)=_ at q
    rw [dist_eq_norm,←lp_two,lp_factor (by norm_num : (0:ℝ)<2),lp_factor (by linarith : 0<p),kernel_factor hc]
    change largest y*profile p (aspect y)=coefficient p*(largest y*profile 2 (aspect y))+largest y*mix c (aspect y)
    linear_combination largest y*q
  have hmix:=mixture_bound w z hz hc
  rw [←val (mem_insert_self ..),fzero] at hmix
  have eu:=mul_le_mul_of_nonneg_left (square_energy n z w hz) (show 0≤coefficient p by dsimp [coefficient];linarith)
  have eq:=energy_linear w (fun i j=>dist (z i) (z j)) (fun i j=>kernelMix c (z i-z j)) (coefficient p) 1
  simp only [one_mul] at eq
  simp_rw [matchD]
  linarith only [eq,eu,hmix]

end RectangleMagnitude
