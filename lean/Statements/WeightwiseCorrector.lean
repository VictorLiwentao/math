module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

section

namespace Corrector
open Polynomial
open scoped Polynomial

noncomputable def hom : List ℤ → ℤ[X] → ℤ[X] → ℤ[X]
  | [], _, _ => 0
  | a::w, u, v => C a * v^w.length + u * hom w u v

def Signs (w : List ℤ) := ∀ a ∈ w, a=1 ∨ a= -1

def Good (w : List ℤ) (m : ℕ) (lead : ℤ) : Prop :=
  ∀ u v : ℤ[X], u.eval 0 = 1 → v.eval 0 = 1 → ∃ q : ℤ[X],
    hom w u v = (v-u)^m*q ∧ q.eval 0 = lead

def Block (n m : ℕ) : Prop := ∃ w : List ℤ, w.length=n ∧ Signs w ∧ ∃ c≠0, Good w m c

theorem hom_append (a b : List ℤ) (u v : ℤ[X]) :
    hom (a++b) u v = hom a u v * v^b.length + u^a.length*hom b u v := by
  induction a with
  | nil => simp [hom]
  | cons x xs ih => simp only [List.cons_append,hom,ih,List.length_cons,List.length_append,pow_add,pow_succ]; ring

theorem hom_scale (s : ℤ) (a : List ℤ) (u v : ℤ[X]) :
    hom (a.map (s*·)) u v = C s * hom a u v := by
  induction a with
  | nil => simp [hom]
  | cons x xs ih => simp only [List.map_cons,hom,List.length_map,map_mul,ih]; ring

theorem hom_one (a : List ℤ) (u v : ℤ[X]) (hu : u.eval 0=1) (hv : v.eval 0=1) :
    (hom a u v).eval 0 = a.sum := by
  induction a with
  | nil => simp [hom]
  | cons x xs ih => simp [hom,eval_add,eval_mul,eval_pow,hu,hv,ih]

/-- Coefficient list for multiplying a homogeneous word by v-u. -/
def diff (s : ℤ) : List ℤ → List ℤ
  | [] => [-s]
  | x::xs => (x-s)::diff x xs

theorem diff_length (s : ℤ) (a : List ℤ) : (diff s a).length = a.length+1 := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp [diff,ih]

theorem hom_diff (s : ℤ) (a : List ℤ) (u v : ℤ[X]) :
    hom (diff s a) u v = (v-u)*hom a u v - C s*v^a.length := by
  induction a generalizing s with
  | nil => simp [diff,hom]
  | cons x xs ih =>
    simp only [diff,hom,diff_length,ih,pow_succ,List.length_cons,map_sub]; ring

def diffs : ℕ → List ℤ → List ℤ
  | 0, w => w
  | m+1, w => diff 0 (diffs m w)

theorem primitive (a : List ℤ) (m : ℕ) : Good (diffs m a) m a.sum := by
  intro u v hu hv
  refine ⟨hom a u v,?_,hom_one a u v hu hv⟩
  induction m with
  | zero => simp [diffs]
  | succ n ih => simp [diffs,hom_diff,ih,pow_succ]; ring

def tensor (a b : List ℤ) := b.flatMap (fun t => a.map (t*·))

theorem tensor_length (a b : List ℤ) : (tensor a b).length=a.length*b.length := by
  induction b with
  | nil => simp [tensor]
  | cons x xs ih => change ((a.map (x*·))++tensor a xs).length=_; simp [ih,Nat.mul_succ,Nat.add_comm]

theorem hom_tensor (a b : List ℤ) (u v : ℤ[X]) :
    hom (tensor a b) u v = hom a u v * hom b (u^a.length) (v^a.length) := by
  induction b with
  | nil => simp [tensor,hom]
  | cons x xs ih =>
    change hom ((a.map (x*·))++tensor a xs) u v = _
    simp only [hom_append,hom_scale,hom,tensor_length,ih, List.length_map,pow_mul]
    ring

theorem tensor_block {n m k j} (A : Block n m) (B : Block k j) (pos : 0<n) : Block (n*k) (m+j) := by
  obtain ⟨a,rfl,sa,c,cn,ca⟩ := A
  obtain ⟨b,rfl,sb,d,dn,db⟩ := B
  refine ⟨tensor a b,tensor_length _ _,?_,c*d*(a.length:ℤ)^j,by positivity,?_⟩
  · intro x hx
    obtain ⟨s,hs,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rcases sb s hs with h|h <;> rcases sa y hy with e|e <;> simp [h,e]
  · intro u v hu hv
    obtain ⟨Q,hQ,q0⟩ := ca u v hu hv
    obtain ⟨R,hR,r0⟩ := db (u^a.length) (v^a.length) (by simp [eval_pow,hu]) (by simp [eval_pow,hv])
    let G := ∑ i ∈ Finset.range a.length, v^i * u^(a.length-1-i)
    have hG : G*(v-u)=v^a.length-u^a.length := geom_sum₂_mul v u _
    have g0 : G.eval 0 = (a.length:ℤ) := by simp [G,eval_finsetSum,eval_mul,eval_pow,hu,hv]
    refine ⟨Q*R*G^j,?_,?_⟩
    · rw [hom_tensor,hQ,hR,←hG,pow_add,mul_pow]; ring
    · simp [eval_mul,eval_pow,q0,r0,g0]

def Positive (n m : ℕ) : Prop := ∃ w : List ℤ, w.length=n ∧ Signs w ∧ ∃ c>0, Good w m c

theorem orient {n m} (A : Block n m) : Positive n m := by
  obtain ⟨w,hw,sw,c,cn,hc⟩ := A
  rcases lt_or_gt_of_ne cn with neg|pos
  · refine ⟨w.map ((-1:ℤ)*·),by simpa using hw,?_, -c,by omega,?_⟩
    · intro t ht
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      rcases sw s hs with e|e <;> simp [e]
    · intro u v hu hv
      obtain ⟨q,e,e'⟩ := hc u v hu hv
      exact ⟨-q,by rw [hom_scale,e]; simp,by simp [eval_neg,e']⟩
  · exact ⟨w,hw,sw,c,pos,hc⟩

theorem concatenate {n k m} (A : Positive n m) (B : Positive k m) : Positive (n+k) m := by
  obtain ⟨a,rfl,sa,c,cp,ca⟩ := A
  obtain ⟨b,rfl,sb,d,dp,db⟩ := B
  refine ⟨a++b,by simp,fun x hx => (List.mem_append.mp hx).elim (sa x) (sb x), c+d,by omega,?_⟩
  intro u v hu hv
  obtain ⟨q,hq,q0⟩ := ca u v hu hv
  obtain ⟨r,hr,r0⟩ := db u v hu hv
  exact ⟨q*v^b.length+u^a.length*r,by rw [hom_append,hq,hr]; ring,
    by simp [eval_add,eval_mul,eval_pow,hu,hv,q0,r0]⟩

theorem power_block {n m} (a : Block n m) (hn : 0<n) (k : ℕ) : Block (n^k) (m*k) := by
  induction k with
  | zero => exact ⟨[1],by simp,by simp [Signs],1,by decide,by simp [Good,hom]⟩
  | succ k ih => simpa [pow_succ,Nat.mul_succ] using tensor_block ih a (Nat.pow_pos hn)

end Corrector

end

section

namespace Corrector

def signTest (w : List ℤ) := w.all fun x => x == 1 || x == -1

theorem certified (a : List ℤ) (m n : ℕ) (len : (diffs m a).length = n)
    (test : signTest (diffs m a) = true) (nz : a.sum ≠ 0) : Block n m := by
  refine ⟨diffs m a,len,?_,a.sum,nz,primitive a m⟩
  intro x hx
  have h := List.all_eq_true.mp test x hx
  simpa using h

theorem pair : Block 2 1 := certified [1] 1 2 (by decide) (by decide) (by decide)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Quotient after 6 exact finite differences for the length-48 sign word. -/
def quotient48 : List ℤ :=
  [1,7,26,70,154,294,506,804,1197,1687,2268,2926,
   3640,4384,5128,5840,6489,7047,7490,7798,7956,7956,7798,7490,
   7047,6489,5840,5128,4384,3640,2926,2268,1687,1197,804,506,
   294,154,70,26,7,1]

theorem block48 : Block 48 6 := certified quotient48 6 48 (by decide) (by decide) (by decide)

/-- Quotient after 7 exact finite differences for the length-112 sign word. -/
def quotient112 : List ℤ :=
  [1,6,22,62,146,302,566,982,1603,2492,3722,5376,
   7548,10344,13882,18292,23715,30302,38212,47608,58652,71500,86296,103166,
   122213,143512,167106,193004,221180,251572,284082,318576,354885,392806,432102,472502,
   513702,555366,597128,638596,679357,718984,757044,793106,826748,857564,885170,909210,
   929363,945350,956942,963968,966322,963968,956942,945350,929363,909210,885170,857564,
   826748,793106,757044,718984,679357,638596,597128,555366,513702,472502,432102,392806,
   354885,318576,284082,251572,221180,193004,167106,143512,122213,103166,86296,71500,
   58652,47608,38212,30302,23715,18292,13882,10344,7548,5376,3722,2492,
   1603,982,566,302,146,62,22,6,1]

theorem block112 : Block 112 7 := certified quotient112 7 112 (by decide) (by decide) (by decide)

/-- Quotient after 8 exact finite differences for the length-144 sign word. -/
def quotient144 : List ℤ :=
  [1,7,29,91,239,553,1161,2255,4108,7092,11698,18558,
   28468,42410,61572,87364,121429,165649,222145,293271,381601,489909,621141,778379,
   964798,1183616,1438038,1731194,2066072,2445448,2871816,3347322,3873705,4452247,5083733,5768421,
   6506021,7295683,8135993,9024977,9960112,10938342,11956098,13009322,14093494,15203662,16334474,17480212,
   18634827,19791975,20945055,22087251,23211579,24310939,25378173,26406129,27387730,28316046,29184368,29986284,
   30715756,31367196,31935538,32416304,32805663,33100483,33298375,33397727,33397727,33298375,33100483,32805663,
   32416304,31935538,31367196,30715756,29986284,29184368,28316046,27387730,26406129,25378173,24310939,23211579,
   22087251,20945055,19791975,18634827,17480212,16334474,15203662,14093494,13009322,11956098,10938342,9960112,
   9024977,8135993,7295683,6506021,5768421,5083733,4452247,3873705,3347322,2871816,2445448,2066072,
   1731194,1438038,1183616,964798,778379,621141,489909,381601,293271,222145,165649,121429,
   87364,61572,42410,28468,18558,11698,7092,4108,2255,1161,553,239,
   91,29,7,1]

theorem block144 : Block 144 8 := certified quotient144 8 144 (by decide) (by decide) (by decide)

/-- Quotient after 9 exact finite differences for the length-192 sign word. -/
def quotient192 : List ℤ :=
  [1,10,53,200,605,1562,3575,7438,14320,25848,44180,72060,
   112848,170520,249636,355276,492945,668448,887735,1156716,1481047,1865890,2315653,2833718,
   3422166,4081508,4810432,5605576,6461336,7369716,8320224,9299816,10292889,11281324,12244579,13159830,
   14002157,14744772,15359285,15816004,16084264,16132780,15930020,15444594,14645654,13503298,11988970,10075848,
   7739213,4956794,1709085,-2020368,-6244711,-10973558,-16212799,-21964440,-28226474,-34992782,-42253064,-49992800,
   -58193242,-66831438,-75880290,-85308648,-95081441,-105159846,-115501495,-126060720,-136788837,-147634470,-158543915,-169461542,
   -180330230,-191091828,-201687634,-212058884,-222147242,-231895282,-241246954,-250148028,-258546513,-266393050,-273641279,-280248180,
   -286174387,-291384474,-295847211,-299535788,-302428006,-304506434,-305758532,-306176740,-305758532,-304506434,-302428006,-299535788,
   -295847211,-291384474,-286174387,-280248180,-273641279,-266393050,-258546513,-250148028,-241246954,-231895282,-222147242,-212058884,
   -201687634,-191091828,-180330230,-169461542,-158543915,-147634470,-136788837,-126060720,-115501495,-105159846,-95081441,-85308648,
   -75880290,-66831438,-58193242,-49992800,-42253064,-34992782,-28226474,-21964440,-16212799,-10973558,-6244711,-2020368,
   1709085,4956794,7739213,10075848,11988970,13503298,14645654,15444594,15930020,16132780,16084264,15816004,
   15359285,14744772,14002157,13159830,12244579,11281324,10292889,9299816,8320224,7369716,6461336,5605576,
   4810432,4081508,3422166,2833718,2315653,1865890,1481047,1156716,887735,668448,492945,355276,
   249636,170520,112848,72060,44180,25848,14320,7438,3575,1562,605,200,
   53,10,1]

theorem block192 : Block 192 9 := certified quotient192 9 192 (by decide) (by decide) (by decide)

/-- Quotient after 8 exact finite differences for the length-208 sign word. -/
def quotient208 : List ℤ :=
  [1,9,43,147,405,959,2029,3935,7122,12188,19916,31310,
   47634,70452,101668,143564,198835,270621,362535,478685,623689,802681,1021307,1285711,
   1602510,1978758,2421900,2939716,3540256,4231766,5022606,5921162,6935755,8074549,9345459,10756061,
   12313505,14024433,15894903,17930319,20135366,22513950,25069142,27803126,30717152,33811494,37085414,40537134,
   44163817,47961557,51925379,56049249,60326095,64747839,69305439,73988939,78787526,83689592,88682800,93754154,
   98890074,104076478,109298872,114542448,119792189,125032981,130249731,135427489,140551571,145607679,150582015,155461387,
   160233306,164886072,169408848,173791720,178025742,182102966,186016456,189760286,193329523,196720195,199929245,202954473,
   205794467,208448525,210916571,213199067,215296922,217211400,218944028,220496506,221870622,223068174,224090900,224940416,
   225618161,226125349,226462929,226631553,226631553,226462929,226125349,225618161,224940416,224090900,223068174,221870622,
   220496506,218944028,217211400,215296922,213199067,210916571,208448525,205794467,202954473,199929245,196720195,193329523,
   189760286,186016456,182102966,178025742,173791720,169408848,164886072,160233306,155461387,150582015,145607679,140551571,
   135427489,130249731,125032981,119792189,114542448,109298872,104076478,98890074,93754154,88682800,83689592,78787526,
   73988939,69305439,64747839,60326095,56049249,51925379,47961557,44163817,40537134,37085414,33811494,30717152,
   27803126,25069142,22513950,20135366,17930319,15894903,14024433,12313505,10756061,9345459,8074549,6935755,
   5921162,5022606,4231766,3540256,2939716,2421900,1978758,1602510,1285711,1021307,802681,623689,
   478685,362535,270621,198835,143564,101668,70452,47634,31310,19916,12188,7122,
   3935,2029,959,405,147,43,9,1]

theorem block208 : Block 208 8 := certified quotient208 8 208 (by decide) (by decide) (by decide)

/-- Quotient after 8 exact finite differences for the length-272 sign word. -/
def quotient272 : List ℤ :=
  [1,9,43,149,421,1029,2253,4521,8450,14890,24972,40160,
   62308,93724,137242,196302,275037,378365,512085,682977,898905,1168921,1503367,1913973,
   2413948,3018062,3742716,4605998,5627724,6829462,8234538,9868024,11756707,13929039,16415069,19246357,
   22455869,26077853,30147697,34701769,39777240,45411890,51643898,58511618,66053342,74307052,83310162,93099250,
   103709781,115175823,127529757,140801983,155020625,170211239,186396529,203596075,221826076,241099112,261423930,282805258,
   305243650,328735364,353272274,378841818,405426983,433006327,461554037,491040023,521430047,552685885,584765519,617623355,
   651210464,685474844,720361700,755813740,791771484,828173582,864957138,902058038,939411279,976951295,1014612277,1052328485,
   1090034551,1127665771,1165158383,1202449829,1239479000,1276186464,1312514676,1348408170,1383813732,1418680554,1452960370,1486607574,
   1519579319,1551835595,1583339285,1614056199,1643955087,1673007631,1701188417,1728474889,1754847286,1780288564,1804784304,1828322606,
   1850893970,1872491166,1893109094,1912744634,1931396487,1949065009,1965752039,1981460723,1996195335,2009961097,2022764001,2034610635,
   2045508014,2055463416,2064484222,2072577760,2079751154,2086011178,2091364116,2095815630,2099370639,2102033213,2103806485,2104692583,
   2104692583,2103806485,2102033213,2099370639,2095815630,2091364116,2086011178,2079751154,2072577760,2064484222,2055463416,2045508014,
   2034610635,2022764001,2009961097,1996195335,1981460723,1965752039,1949065009,1931396487,1912744634,1893109094,1872491166,1850893970,
   1828322606,1804784304,1780288564,1754847286,1728474889,1701188417,1673007631,1643955087,1614056199,1583339285,1551835595,1519579319,
   1486607574,1452960370,1418680554,1383813732,1348408170,1312514676,1276186464,1239479000,1202449829,1165158383,1127665771,1090034551,
   1052328485,1014612277,976951295,939411279,902058038,864957138,828173582,791771484,755813740,720361700,685474844,651210464,
   617623355,584765519,552685885,521430047,491040023,461554037,433006327,405426983,378841818,353272274,328735364,305243650,
   282805258,261423930,241099112,221826076,203596075,186396529,170211239,155020625,140801983,127529757,115175823,103709781,
   93099250,83310162,74307052,66053342,58511618,51643898,45411890,39777240,34701769,30147697,26077853,22455869,
   19246357,16415069,13929039,11756707,9868024,8234538,6829462,5627724,4605998,3742716,3018062,2413948,
   1913973,1503367,1168921,898905,682977,512085,378365,275037,196302,137242,93724,62308,
   40160,24972,14890,8450,4521,2253,1029,421,149,43,9,1]

theorem block272 : Block 272 8 := certified quotient272 8 272 (by decide) (by decide) (by decide)

theorem block16 : Block 16 4 := power_block pair (by decide) 4
theorem block8192 : Block 8192 13 := power_block pair (by decide) 13

theorem packet0 : Block 28179280429056 52 := (tensor_block (tensor_block (tensor_block (tensor_block (tensor_block block144 block144 (by decide)) block192 (by decide)) block192 (by decide)) block192 (by decide)) block192 (by decide))

theorem packet1 : Block 87668872445952 52 := (tensor_block (tensor_block (tensor_block (tensor_block (tensor_block (tensor_block block48 block48 (by decide)) block48 (by decide)) block112 (by decide)) block192 (by decide)) block192 (by decide)) block192 (by decide))

theorem packet2 : Block 418591807635456 52 := (tensor_block (tensor_block (tensor_block (tensor_block (tensor_block (tensor_block block16 block112 (by decide)) block112 (by decide)) block208 (by decide)) block272 (by decide)) block192 (by decide)) block192 (by decide))

theorem packet3 : Block 1717359853174784 52 := (tensor_block (tensor_block (tensor_block (tensor_block (tensor_block block112 block208 (by decide)) block208 (by decide)) block208 (by decide)) block208 (by decide)) block8192 (by decide))

/-- Stong’s four independently oriented sign blocks give exact order 52. -/
theorem seed : Positive (2^51) 52 := by
  have h := concatenate (concatenate (concatenate (orient packet0) (orient packet1)) (orient packet2)) (orient packet3)
  exact h

end Corrector

end

section

namespace Corrector
open Polynomial Finset
open scoped Polynomial
abbrev Cube n := Finset (Fin n)
def slice (n j : ℕ) := (univ : Finset (Fin n)).powersetCard j
def sign (b : Bool) : ℤ := if b then -1 else 1
def imbalance {n} (f : Cube n → Bool) (j : ℕ) := ∑ x ∈ slice n j, sign (f x)
def wapb {n} (f : Cube n → Bool) : Prop := ∀ j, |imbalance f j| ≤ 1
def dotSign {n} (x a : Cube n) : ℤ := ∏ i∈a, if i∈x then -1 else 1
def walsh {n} (f : Cube n → Bool) (a : Cube n) := ∑ x, sign (f x)*dotSign x a
def band {n} (f : Cube n → Bool) (h : ℕ) := ∑ a∈slice n h, walsh f a
def exactOrder {n} (f : Cube n → Bool) (k : ℕ) := (∀ h≤k, band f h = 0) ∧ band f (k+1) ≠ 0

theorem all_odd (b j : ℕ) (hj : j < 2^b) : ((2^b-1).choose j)%2=1 := by
  induction b generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    simp [this]
  | succ b ih =>
    have hp : 0 < 2^b := Nat.pow_pos (by decide)
    let n := 2^(b+1)-1
    have hn : n%2=1 ∧ n/2=2^b-1 := by dsimp [n]; rw [pow_succ]; omega
    have congr := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := j) (p := 2)
    have hj' : j/2<2^b := by rw [pow_succ] at hj; omega
    have hchoose : (1:ℕ).choose (j%2) = 1 := by rcases Nat.mod_two_eq_zero_or_one j with e|e <;> simp [e]
    change (n.choose j)%2=1
    change n.choose j % 2 = _ % 2 at congr
    simpa [hn.1,hn.2,hchoose,ih _ hj'] using congr

theorem choose_slice {n j} (odd : (n.choose j)%2=1) (d : ℤ) (sg : d=1 ∨ d= -1) :
    ∃ P : Finset (Cube n), P⊆slice n j ∧
      (∑ x ∈ slice n j, sign (decide (x ∉ P)))=d := by
  let S := slice n j
  have hcard : S.card = n.choose j := by simp [S,slice]
  let k := if d=1 then (S.card+1)/2 else S.card/2
  have ks : k≤S.card := by dsimp [k]; split <;> omega
  obtain ⟨P,ps,pc⟩ := Finset.exists_subset_card_eq ks
  refine ⟨P,ps,?_⟩
  have sum : (∑ x∈S, sign (decide (x∉P))) = (P.card:ℤ)-(S.card-P.card : ℕ) := by
    have eq x : sign (decide (x∉P)) = (if x∈P then (1:ℤ) else -1) := by by_cases h : x∈P <;> simp [sign,h]
    simp only [eq,Finset.sum_ite,Finset.sum_const,Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ps,← Finset.sdiff_eq_filter]
    simp [Finset.card_sdiff_of_subset ps,sub_eq_add_neg]
  rw [sum,pc]
  rcases sg with rfl|rfl <;> simp [k] <;> omega

theorem realize {n} (d : Fin (n+1) → ℤ) (sg : ∀ j, d j=1 ∨ d j= -1)
    (odd : ∀ j≤n, (n.choose j)%2=1) :
    ∃ f : Cube n → Bool, wapb f ∧ ∀ j : Fin (n+1), imbalance f j = d j := by
  classical
  choose P sub sums using fun j : Fin (n+1) => choose_slice (odd _ (by omega : j.val≤n)) (d j) (sg j)
  let f (x : Cube n) := decide (x ∉ P ⟨x.card,by have := card_le_univ x; simp at this; omega⟩)
  have ok (j : Fin (n+1)) : imbalance f j=d j := by
    rw [← sums j]
    apply sum_congr rfl
    intro x hx
    have e := (Finset.mem_powersetCard.mp hx).2
    change sign (decide (x ∉ P ⟨x.card,_⟩)) = _
    have eq (hp : x.card<n+1) : (⟨x.card,hp⟩ : Fin (n+1))=j := Fin.ext e
    rw [eq]
  refine ⟨f,?_,ok⟩
  intro j
  by_cases hj : j≤n
  · have e := ok ⟨j,by omega⟩
    rcases sg ⟨j,by omega⟩ with t|t <;> simp_all
  · have es : slice n j=∅ := Finset.powersetCard_eq_empty.mpr (by simpa using (Nat.lt_of_not_ge hj))
    simp [imbalance,es]

noncomputable def transform {n} (f : Cube n → Bool) : ℤ[X] :=
  ∑ a, C (walsh f a)*X^a.card

theorem transform_coeff {n} (f : Cube n → Bool) (h : ℕ) :
    (transform f).coeff h = band f h := by
  classical
  simp only [transform,finsetSum_coeff,coeff_C_mul_X_pow,band]
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp [slice,eq_comm]

theorem characters {n} (x : Cube n) :
    (∑ a : Cube n, C (dotSign x a)*X^a.card : ℤ[X]) = (1-X)^x.card * (1+X)^(n-x.card) := by
  classical
  let h (i : Fin n) : ℤ := if i∈x then -1 else 1
  have term (a : Cube n) : (∏ i∈a, C (h i)*X : ℤ[X]) = C (dotSign x a)*X^a.card := by
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    congr 1
    exact (map_prod (C : ℤ →+* ℤ[X]) _ _).symm
  rw [← Finset.sum_congr rfl (fun a _ => term a)]
  have expand := Fintype.prod_add (fun i => C (h i)*X : Fin n → ℤ[X]) (fun _ => 1)
  simp only [Finset.prod_const_one,mul_one] at expand
  rw [← expand]
  have on (i) : C (h i)*X+1 = (if i∈x then 1-X else 1+X : ℤ[X]) := by
    by_cases e : i∈x <;> simp [h,e] <;> ring
  simp_rw [on]
  simp [Finset.prod_ite,← Finset.sdiff_eq_filter,Finset.card_sdiff_of_subset (Finset.subset_univ x)]

theorem transform_sum {n} (f : Cube n → Bool) :
    transform f = ∑ j : Fin (n+1), C (imbalance f j)*(1-X)^j.val*(1+X)^(n-j.val) := by
  classical
  have start : transform f = ∑ x, C (sign (f x)) *((1-X)^x.card*(1+X)^(n-x.card)) := by
    simp only [transform,walsh,map_sum,Finset.sum_mul,map_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← characters x,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [start]
  have filter (j : Fin (n+1)) : slice n j = univ.filter (fun x : Cube n => x.card=j.val) := by ext x; simp [slice]
  simp only [imbalance,filter,map_sum,Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hx : x.card ≤ n := by simpa using Finset.card_le_univ x
  let i : Fin (n+1) := ⟨x.card,by omega⟩
  rw [Finset.sum_eq_single i]
  · simp [i,mul_assoc]
  · intro b _ ne
    have nb : x.card≠b.val := fun eb => ne (Fin.ext eb.symm)
    simp [nb]
  · simp

theorem hom_expansion (w : List ℤ) (u v : ℤ[X]) :
    hom w u v = ∑ i : Fin w.length, C (w.get i)*u^i.val*v^(w.length-1-i.val) := by
  induction w with
  | nil => simp [hom]
  | cons a w ih =>
    change hom (a::w) u v = ∑ i : Fin (w.length+1), C ((a::w).get i)*u^i.val*v^((a::w).length-1-i.val)
    rw [Fin.sum_univ_succ]
    simp only [hom,ih,Fin.val_zero,pow_zero,mul_one,List.length_cons,Nat.add_sub_cancel,Nat.sub_zero,List.get_cons_zero]
    rw [Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    have get : (a::w).get j.succ = w.get j := rfl
    simp only [Fin.val_succ,get,pow_succ]
    rw [show w.length-(j.val+1)=w.length-1-j.val by omega]
    ring

end Corrector

end

section

namespace Corrector
open Polynomial
open scoped Polynomial

theorem block_to_function {n m} (B : Block (n+1) m) (hm : 0<m)
    (odd : ∀ j≤n, (n.choose j)%2=1) :
    ∃ f : Cube n → Bool, wapb f ∧ exactOrder f (m-1) := by
  obtain ⟨w,hw,ss,lead,ne,good⟩ := B
  cases w with
  | nil => simp at hw
  | cons a w =>
    simp at hw
    subst n
    let xs := a::w
    let d (j : Fin xs.length) := xs.get j
    obtain ⟨f,hf,df⟩ := realize d (fun j => ss _ (List.get_mem ..)) odd
    have poly : transform f = hom xs (1-X) (1+X) := by
      rw [transform_sum,hom_expansion]
      apply Finset.sum_congr rfl
      intro j _
      rw [df j]
      rfl
    obtain ⟨Q,e,q0⟩ := good (1-X) (1+X) (by simp [eval_sub]) (by simp [eval_add])
    have step : ((1+X)-(1-X) : ℤ[X]) = C 2*X := by norm_num; ring
    have coeff (h : ℕ) : band f h = (2:ℤ)^m * (if m≤h then Q.coeff (h-m) else 0) := by
      rw [← transform_coeff,poly,e,step,mul_pow,← map_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    refine ⟨f,hf,?_,?_⟩
    · intro h hh
      rw [coeff,if_neg (by omega),mul_zero]
    · rw [show m-1+1=m by omega,coeff,if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,q0]
      exact mul_ne_zero (pow_ne_zero _ (by decide)) ne

theorem packet_family (r j : ℕ) (hj : j≤r) :
    Block (2^(51*r)) (51*r+j) := by
  obtain ⟨w,hw,sw,c,cp,gw⟩ := seed
  have s : Block (2^51) 52 := ⟨w,hw,sw,c,cp.ne',gw⟩
  have ordinary := power_block pair (by decide) 51
  have upgraded := power_block s (by decide) j
  have rest := power_block ordinary (by decide) (r-j)
  have all := tensor_block upgraded rest (by positivity)
  convert all using 1
  · simp only [← pow_mul,←pow_add]
    congr 1
    omega
  · omega

/-- All r+1 orders in the complete run of 51r ones are attained. -/
theorem orders_on_full_runs (r j : ℕ) (hr : 0<r) (hj : j≤r) :
    ∃ f : Cube (2^(51*r)-1) → Bool, wapb f ∧ exactOrder f (51*r+j-1) := by
  have pos : 0 < 2^(51*r) := Nat.pow_pos (by decide)
  apply block_to_function (n := 2^(51*r)-1) (m := 51*r+j) _ (by omega)
  · intro i hi; exact all_odd _ _ (by omega)
  · simpa [Nat.sub_add_cancel (by omega : 1≤2^(51*r))] using packet_family r j hj

/-- Literal failure of the conjectured order bound at n=2^51-1. -/
theorem exceeds_digit_bound :
    ∃ (n : ℕ) (f : Cube n → Bool), wapb f ∧ exactOrder f 51 ∧ (Nat.digits 2 n).sum - 1 < 51 := by
  obtain ⟨f,hf,ho⟩ := orders_on_full_runs 1 1 (by decide) (by decide)
  exact ⟨2^51-1,f,hf,ho,by decide⟩

end Corrector

end
