module

public import SolvedProblems.PermutationFirstMinimum
public import SolvedProblems.PermutationSumWeights
public import SolvedProblems.AtomicGrowthStages
public import Mathlib.Analysis.Subadditive

@[expose] public section

open AtomicGrowth Finset Filter
open scoped Topology

namespace PermutationLimit

theorem sum_supermultiplicative {A : Class} (hs : SumClosed A) (m n : ℕ) :
    (level A m).card*(level A n).card ≤ (level A (m+n)).card := by
  classical
  let f (z : Word × Word) := direct z.1 z.2
  let S := level A m ×ˢ level A n
  have incl : S.image f ⊆ level A (m+n) := by
    intro w hw
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨up,ul,um⟩ := mem_level.mp hu
    obtain ⟨vp,vl,vm⟩ := mem_level.mp hv
    exact mem_level.mpr ⟨direct_perm up vp,by simp [f,ul,vl],hs _ um _ vm⟩
  have inj : Set.InjOn f S := by
    rintro ⟨u,v⟩ h ⟨u',v'⟩ h' eq
    have ul := (mem_level.mp (mem_product.mp h).1).2.1
    have ul' := (mem_level.mp (mem_product.mp h').1).2.1
    change u ++ v.map (u.length+·) = u' ++ v'.map (u'.length+·) at eq
    have hu : u=u' := by
      have := congrArg (List.take m) eq
      simpa [List.take_append,ul,ul'] using this
    subst u'
    have vm := List.append_cancel_left eq
    exact Prod.ext rfl (List.map_injective_iff.mpr (fun _ _ => Nat.add_left_cancel) vm)
  have h := card_le_card incl
  rwa [card_image_of_injOn inj,card_product] at h

/-- Supermultiplicativity supplies a genuine growth rate. Polynomially
attenuated peaks force its value to equal the global exponential upper bound. -/
theorem growth_from_peaks {A : Class} (hs : SumClosed A) (all : ∀ n, (level A n).Nonempty)
    {L : ℝ} (pos : 0<L) (upper : ∀ n, 0<n → ((level A n).card:ℝ)≤L^n)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (peak : ∀ i, weight L (t i)/2048 ≤ (level A (t i)).card) :
    Tendsto (growth A) atTop (𝓝 L) := by
  let a (n) := ((level A n).card:ℝ)
  have ap (n) : 0<a n := by dsimp [a]; exact_mod_cast card_pos.mpr (all n)
  have sub : Submultiplicative (fun n => (a n)⁻¹) := by
    intro m n
    rw [←mul_inv_rev,mul_comm]
    apply inv_anti₀ (mul_pos (ap _) (ap _))
    dsimp [a]; exact_mod_cast sum_supermultiplicative hs m n
  have lim := sub.tendsto_lim (fun n => (inv_pos.mpr (ap n)).le)
  have low : ∀ᶠ n : ℕ in atTop, L⁻¹ ≤ ((a n)⁻¹)^((n:ℝ)⁻¹) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have up := inv_anti₀ (ap n) (upper n hn)
    have hh := Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg pos.le _)) up (by positivity : 0≤(n:ℝ)⁻¹)
    rwa [Real.inv_rpow (pow_nonneg pos.le _),Real.pow_rpow_inv_natCast pos.le hn.ne'] at hh
  have limpos := (inv_pos.mpr pos).trans_le (ge_of_tendsto lim low)
  have ag : Tendsto (growth A) atTop (𝓝 sub.lim⁻¹) := (lim.inv₀ limpos.ne').congr (fun n => by
    simp only [Function.comp_apply,Real.inv_rpow (ap n).le,inv_inv]; rfl)
  have mg := inv_anti₀ (inv_pos.mpr pos) (ge_of_tendsto lim low)
  rw [inv_inv] at mg
  suffices eq : sub.lim⁻¹=L by rwa [eq] at ag
  by_contra ne
  obtain ⟨r,lr,rl⟩ := exists_between (lt_of_le_of_ne mg ne)
  have rp := (inv_pos.mpr limpos).trans lr
  have hi := (ag.comp ht).eventually (eventually_lt_nhds lr)
  have decay := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg rp.le pos.le)
    ((div_lt_one pos).mpr rl)).comp ht).const_mul 2048
  rw [mul_zero] at decay
  obtain ⟨i,cut,bd,ip⟩ := (hi.and ((decay.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))).and
    (ht.eventually_ge_atTop 1))).exists
  let n := t i
  have np : 0<n := ip
  have pp : 0<(n:ℝ) := by exact_mod_cast np
  change a n ^ ((n:ℝ)⁻¹) < r at cut
  have hu := pow_le_pow_left₀ (Real.rpow_nonneg (ap n).le _) cut.le n
  rw [Real.rpow_inv_natCast_pow (ap n).le np.ne'] at hu
  have h := (peak i).trans hu
  change (L^n/(n:ℝ)^2)/2048 ≤ r^n at h
  have h1 := (div_le_iff₀ (sq_pos_of_pos pp)).mp ((div_le_iff₀ (by norm_num)).mp h)
  change 2048*((n:ℝ)^2*(r/L)^n)<1 at bd
  rw [div_pow] at bd
  have e : 2048*((n:ℝ)^2*(r^n/L^n)) = (r^n*2048*(n:ℝ)^2)/L^n := by ring
  rw [e] at bd
  have h2 := (div_lt_iff₀ (pow_pos pos _)).mp bd
  linarith only [h1,h2]

end PermutationLimit
