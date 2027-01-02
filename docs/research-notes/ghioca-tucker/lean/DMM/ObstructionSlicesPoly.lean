import DMM.ObstructionPencil
import Mathlib.Tactic.ComputeDegree

/-! The normal octic on the two slices through the branch point x=0.
The two signs are treated uniformly by working with i² = −1. -/
namespace DMM.CM
noncomputable section
open Polynomial
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def sliceVal (i x : ℂ) := 2*i*x^8 + 3*i*x^7 - 12*i*x^6 + 10*i*x^5 - 62*i*x^4 - 17*i*x^3 + 192*i*x^2 - 24*i*x + 2*x^8 + 4*x^7 + 4*x^6 - 4*x^5 - 14*x^4 + 32*x^3 - 64*x^2 - 32*x + 192

def sliceDer (i x : ℂ) := 16*i*x^7 + 21*i*x^6 - 72*i*x^5 + 50*i*x^4 - 248*i*x^3 - 51*i*x^2 + 384*i*x - 24*i + 16*x^7 + 28*x^6 + 24*x^5 - 20*x^4 - 56*x^3 + 96*x^2 - 128*x - 32

def slicePoly (i : ℂ) : ℂ[X] :=
  C (2*i + 2)* X ^ 8 +
  C (3*i + 4)* X ^ 7 +
  C (4 - 12*i)* X ^ 6 +
  C (10*i - 4)* X ^ 5 +
  C (-62*i - 14)* X ^ 4 +
  C (32 - 17*i)* X ^ 3 +
  C (192*i - 64)* X ^ 2 +
  C (-24*i - 32)* X ^ 1 +
  C (192)

lemma slice_eval (i x : ℂ) : (slicePoly i).eval x = sliceVal i x := by
  simp only [slicePoly,eval_add,eval_mul,eval_C,eval_pow,eval_X,sliceVal]
  ring

lemma slice_der_eval (i x : ℂ) : (derivative (slicePoly i)).eval x = sliceDer i x := by
  simp [slicePoly,sliceDer]
  ring

lemma slice_lead {i : ℂ} (hi : i^2 = -1) : 2*i + 2 ≠ 0 := by
  intro h
  have e : (8 : ℂ) = 0 := by linear_combination (2 - 2*i) * h + 4*hi
  norm_num at e

lemma slice_degree {i : ℂ} (hi : i^2 = -1) : (slicePoly i).natDegree = 8 := by
  have h := slice_lead hi
  unfold slicePoly
  compute_degree!

/-- Bézout certificate. The two multipliers are integral Gaussian
polynomials. The third multiplier reduces the identity modulo i²+1. -/
lemma slice_no_multiple {i x : ℂ} (hi : i^2 = -1)
    (hp : sliceVal i x = 0) (hd : sliceDer i x = 0) : False := by
  unfold sliceVal at hp
  unfold sliceDer at hd
  have e : (41418056420106296297859648325217408264704 : ℂ) = 0 := by
    linear_combination (2015559759360412726648531906756567552*i*x^6 + 5695267063970548220856138234031941472*i*x^5 - 13336614771743421536141316195952922829*i*x^4 + 40946011011843147759264999526307280620*i*x^3 - 115746218637054788379199509424674418205*i*x^2 - 71436157921497222983586957303639155436*i*x + 311405701446479795683394213350151448*i + 11476919184780234776646057713226850816*x^6 + 17681899359626530192634973432753338400*x^5 - 8764444098828488172781839121937490033*x^4 + 22574377598713503669315226520553764072*x^3 - 84769499897625519950742611899196156461*x^2 + 9210671930150030414612028466739562912*x + 224148462573651583828139546345005392776) * hp +
      (-251944969920051590831066488344570944*i*x^7 - 722189629600782021005039410637075192*i*x^6 + 3086376504454106105111505916681930915*i*x^5 - 7300668756508606548851743449417771268*i*x^4 + 26481755162643905625291440166000495239*i*x^3 + 22627220071634117766698096341404435588*i*x^2 - 55660120444848963737715102423780491928*i*x - 23080928016967634541722934816089825664*i - 1434614898097529347080757214153356352*x^7 - 2531932709222152430966758147450981844*x^6 + 1550026353286482969779088035107178687*x^5 - 4071210529692053696302826264155802388*x^4 + 21840040358281139388806533283090931831*x^3 - 7713684644992191640949477090731437952*x^2 - 66488096050139720814040206088996779240*x + 33265816300862017754431066794920979136) * hd -
      (591334964088738878124845362904392704*x^13 + 18581934219992838651018453633452591710*x^12 - 18901818140934171077159047067784753840*x^11 + 57920740036760624496044700997155841722*x^10 + 287871251370897645889353561802865031368*x^9 - 810679564634054433255503063810114377126*x^8 - 2027449417005599044825834244588360946216*x^7 + 2726318617275260091839425794604134658574*x^6 + 3620725299085868157837447670790789347456*x^5 - 170985432990696280590107351823045595440*x^4 + 5672899703936575956101307211384888851648*x^3 - 18965154518882214067678185303054265437120*x^2 - 7534707204673912049412845972328164883456*x + 553942272407223229001350435586155815936) * hi
  norm_num at e

lemma slice_separable {i : ℂ} (hi : i^2 = -1) : (slicePoly i).Separable := by
  rw [separable_def,cp_roots]
  intro x
  rw [slice_eval,slice_der_eval]
  exact or_iff_not_imp_left.mpr fun h hd => slice_no_multiple hi (not_not.mp h) hd

lemma slice_regular {i x : ℂ} (hi : i^2 = -1) (h : sliceVal i x = 0) :
    x^3-x ≠ 0 := by
  intro e
  have eq : x * (x-1) * (x+1) = 0 := by linear_combination e
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at eq
  unfold sliceVal at h
  rcases eq with (rfl|rfl)|rfl
  · norm_num at h
  · have e' : (22864 : ℂ) = 0 := by
      linear_combination (120 - 92*i) * h + 8464 * hi
    norm_num at e'
  · have e' : (36304 : ℂ) = 0 := by
      linear_combination (120 - 148*i) * h + 21904 * hi
    norm_num at e'
end
end DMM.CM
