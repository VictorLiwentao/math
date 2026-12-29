module

public import SolvedProblems.CompactDyadicBranch
public import SolvedProblems.CompactDyadicTests

/-! Gluing two branches at their zero sites. Distinct labels may represent the same point. -/

@[expose] public section
noncomputable section
namespace OnePointGap.Dyadic
open Finset Real Filter Topology

variable {I J : Type*}

theorem push (e : I → J) (S : Set I) (d : J→J→ℝ) (t : ℝ) :
    ratios S (fun i j => d (e i) (e j)) t ⊆ ratios (e '' S) d t := by
  classical
  rintro r (rfl|⟨F,a,hF,he,hr⟩)
  · exact Or.inl rfl
  · let b (j : J) := ∑ i ∈ F with e i = j,a i
    have trans (g : J → ℝ) :
        ∑ j ∈ F.image e, b j * g j = ∑ i ∈ F, a i * g (e i) := by
      rw [← Finset.sum_fiberwise_of_maps_to (show ∀ i ∈ F, e i ∈ F.image e from
        fun _ hi => mem_image_of_mem _ hi) (fun i => a i * g (e i))]
      apply sum_congr rfl
      intro j _
      rw [show b j = _ from rfl, Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    have H : form (F.image e) b (kernel d t) =
        form F a (kernel (fun i j => d (e i) (e j)) t) := by
      simp only [form,mul_assoc,← Finset.mul_sum]
      rw [trans (fun j => ∑ k ∈ F.image e, b k * kernel d t j k)]
      apply sum_congr rfl
      intro i _
      rw [trans (fun k => kernel d t (e i) k)]
      rfl
    have T := trans (fun _ => 1)
    simp only [mul_one] at T
    refine Or.inr ⟨F.image e,b,?_,by rwa [H],by rwa [H,T]⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨i,hF hi,rfl⟩

theorem image_ratios [Nonempty I] (e : I → J) (S : Set I) (d : J→J→ℝ) (t : ℝ) :
    ratios (e '' S) d t = ratios S (fun i j => d (e i) (e j)) t := by
  classical
  apply Set.Subset.antisymm _ (push e S d t)
  let v (j : J) : I := if h : j ∈ e '' S then h.choose else Classical.arbitrary _
  have hv {j : J} (h : j ∈ e '' S) : v j ∈ S ∧ e (v j) = j := by
    simp only [v,dite_eq_left h]
    exact h.choose_spec
  apply Set.Subset.trans _ ((push v (e '' S) (fun i j => d (e i) (e j)) t).trans
    (ratios_mono (show v '' (e '' S) ⊆ S by rintro _ ⟨i,hi,rfl⟩; exact (hv hi).1) _ _))
  rintro r (rfl|⟨F,a,hF,he,hr⟩)
  · exact Or.inl rfl
  · have H : form F a (kernel (fun i j => d (e (v i)) (e (v j))) t) = form F a (kernel d t) := by
      unfold form kernel
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      dsimp only
      rw [(hv (hF hi)).2,(hv (hF hj)).2]
    exact Or.inr ⟨F,a,hF,by rwa [H],by rwa [H]⟩

theorem extend_form {F G : Finset I} (h : F ⊆ G) (a : I → ℝ) (K : I → I → ℝ) :
    ∃ b : I → ℝ, (∑ i ∈ G,b i) = ∑ i ∈ F,a i ∧ form G b K = form F a K := by
  classical
  let b (i : I) := if i ∈ F then a i else 0
  have sumB (g : I → ℝ) : ∑ i ∈ G, b i * g i = ∑ i ∈ F, a i * g i := by
    rw [← sum_subset h (f:=fun i => b i * g i) (fun i _ hi => by simp [b,hi])]
    exact sum_congr rfl fun i hi => by simp [b,hi]
  refine ⟨b, by simpa using sumB (fun _ => 1), ?_⟩
  simp only [form,mul_assoc,← Finset.mul_sum]
  rw [sumB (fun i => ∑ j ∈ G,b j * K i j)]
  apply sum_congr rfl
  intro i _
  rw [sumB (K i)]

abbrev Label := Bool × Point
def distance (c : ℝ) (i j : Label) :=
  if i.1=j.1 then scaledDist c i.2 j.2 else rad c (p i.2) + rad c (p j.2)
def both (S : Set Point) : Set Label := {i | i.2 ∈ S}
def double (F : Finset Point) : Finset Label := univ ×ˢ F

def lift (c t : ℝ) (b : Label → ℝ) (i : Label) := b i * exp (t*rad c (p i.2))
def restrict (b : Label → ℝ) (x : Bool) (i : Point) := b (x,i)
def mass (F : Finset Point) (b : Point → ℝ) := ∑ i∈F,b i
def val (c t : ℝ) (F : Finset Point) (b : Point → ℝ) := ∑ i∈F,b i*exp (t*rad c (p i))

theorem double_value (c t : ℝ) (F : Finset Point) (b : Label → ℝ) :
    ∑ i ∈ double F, lift c t b i =
      val c t F (restrict b true) + val c t F (restrict b false) := by
  rw [double,sum_product,Fintype.sum_bool]; rfl

theorem cross (c t : ℝ) (F : Finset Point) (b : Label → ℝ) {x y : Bool} (h : x ≠ y) :
    ∑ i∈F,∑ j∈F,lift c t b (x,i)*lift c t b (y,j)*kernel (distance c) t (x,i) (y,j) =
      mass F (restrict b x) * mass F (restrict b y) := by
  rw [mass,mass,Finset.sum_mul]
  simp only [restrict,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [lift,kernel,distance,ite_eq_right h,mul_add,neg_add,Real.exp_add,Real.exp_neg]
  field_simp

theorem double_energy (c t : ℝ) (F : Finset Point) (b : Label → ℝ) :
    form (double F) (lift c t b) (kernel (distance c) t) =
      form F (restrict b true) (gram c t) + form F (restrict b false) (gram c t) +
        2*mass F (restrict b true)*mass F (restrict b false) := by
  have branchE (x : Bool) :
      ∑ i∈F,∑ j∈F,lift c t b (x,i)*lift c t b (x,j)*kernel (distance c) t (x,i) (x,j) =
      form F (restrict b x) (gram c t) := by
    simpa only [form,lift,restrict,kernel,distance,ite_true] using conjugate_form c t F (restrict b x)
  simp only [form,double,sum_product,Fintype.sum_bool,Finset.sum_add_distrib]
  rw [branchE,branchE,cross _ _ _ _ (by decide : true ≠ false),cross _ _ _ _ (by decide : false ≠ true)]
  unfold form
  ring

theorem double_upper (c t : ℝ) (S : Set Point) (U : ℝ) (hU : 0<2*U-1)
    (h : ∀ F : Finset Point, (↑F : Set Point) ⊆ S → ∀ b l,
      2*l*val c t F b + (mass F b - l)^2 ≤ form F b (gram c t) + l^2*U) :
    2*U-1 ∈ upperBounds (ratios (both S) (distance c) t) := by
  rintro r (rfl|⟨F,a,hF,he,rfl⟩)
  · exact hU.le
  let G := F.image Prod.snd
  have hg : (↑G : Set Point) ⊆ S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hF hi
  have sub : F ⊆ double G := fun i hi => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩
  obtain ⟨a',hv,hE⟩ := extend_form sub a (kernel (distance c) t)
  let b (i : Label) := a' i / exp (t*rad c (p i.2))
  have L : a' = lift c t b := by ext i; simp [lift,b]
  apply ratio_bound he hU
  intro l
  rw [← hv,← hE,L,double_value,double_energy]
  nlinarith only [h G hg (restrict b true) l,h G hg (restrict b false) l,
    sq_nonneg (mass G (restrict b true)+mass G (restrict b false)-l)]

end OnePointGap.Dyadic
