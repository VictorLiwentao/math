module

public import SolvedProblems.GranularBipartite
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace GranularTopology
open Finset
open Classical
noncomputable section

def Biclique {m : ℕ} (B : Fin m → Fin m → Prop) (k : ℕ) : Prop :=
  ∃ X Y : Finset (Fin m), X.card = k ∧ Y.card = k ∧ ∀ x ∈ X, ∀ y ∈ Y, B x y

abbrev LeftPart (m k h : ℕ) := Fin m ⊕ Fin (h-k)
abbrev RightPart (m k b f : ℕ) := Fin m × Fin b ⊕ Fin (f-b*k)
abbrev Isolated (m k b f : ℕ) := Fin (f-(b+1)*(m-k))
abbrev Network (m k b h f : ℕ) := Vertex (LeftPart m k h) (RightPart m k b f) (Isolated m k b f)

/-- Only the old-to-old arcs depend on the input bipartite graph. -/
def padded {m} (B : Fin m → Fin m → Prop) (k b h f : ℕ) :
    LeftPart m k h → RightPart m k b f → Prop :=
  Sum.elim (fun l => Sum.elim (fun t => B l t.1) (fun _ => True)) (fun _ _ => True)

def network {m} (B : Fin m → Fin m → Prop) (k b h f : ℕ) :
    Network m k b h f → Network m k b h f → Prop :=
  sync (J := Isolated m k b f) (padded B k b h f)

theorem padded_forward {m k b h f : ℕ} {B : Fin m → Fin m → Prop}
    (kh : k ≤ h) (bk : b*k ≤ f) (hf : h ≤ f) (clique : Biclique B k) :
    Rect (padded B k b h f) h f := by
  obtain ⟨X,Y,cx,cy,good⟩ := clique
  let A := X.disjSum (univ : Finset (Fin (h-k)))
  let T := (Y ×ˢ (univ : Finset (Fin b))).disjSum (univ : Finset (Fin (f-b*k)))
  have ca : A.card = h := by simp only [A,card_disjSum,cx,card_univ,Fintype.card_fin]; omega
  have ct : T.card = f := by
    simp only [T,card_disjSum,card_product,cy,card_univ,Fintype.card_fin,Nat.mul_comm k b]
    omega
  refine ⟨A,T,ca.ge,ct.symm ▸ hf,by rw [ca,ct],?_⟩
  intro a ha t ht
  cases a with
  | inr _ => trivial
  | inl x =>
    cases t with
    | inr _ => trivial
    | inl p =>
      exact good x (inl_mem_disjSum.mp ha) p.1 (mem_product.mp (inl_mem_disjSum.mp ht)).1

theorem padded_backward {m k b h f : ℕ} {B : Fin m → Fin m → Prop}
    (km : k ≤ m) (kh : k ≤ h) (bk : b*k ≤ f) (twins : b=m-k+1)
    (rect : Rect (padded B k b h f) h f) : Biclique B k := by
  classical
  obtain ⟨A,T,ca,_,amount,edges⟩ := rect
  have ca_split := card_toLeft_add_card_toRight (u := A)
  have ct_split := card_toLeft_add_card_toRight (u := T)
  have aleft : A.toLeft.card ≤ m := by simpa using A.toLeft.card_le_univ
  have anew : A.toRight.card ≤ h-k := by simpa using A.toRight.card_le_univ
  have tnew : T.toRight.card ≤ f-b*k := by simpa using T.toRight.card_le_univ
  let ids := T.toLeft.image Prod.fst
  have thin : T.toLeft ⊆ ids ×ˢ (univ : Finset (Fin b)) :=
    fun p hp => mem_product.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,mem_univ _⟩
  have ct : T.toLeft.card ≤ ids.card*b := by
    simpa only [card_product,card_univ,Fintype.card_fin] using card_le_card thin
  have ci : k ≤ ids.card := by
    by_contra! low
    have prod := Nat.mul_le_mul_right b (show ids.card+1 ≤ k by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k b] at prod
    omega
  obtain ⟨X,hx,cx⟩ := exists_subset_card_eq (s := A.toLeft) (show k ≤ A.toLeft.card by omega)
  obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq ci
  refine ⟨X,Y,cx,cy,?_⟩
  intro x xin y yin
  obtain ⟨p,hp,py⟩ := mem_image.mp (hy yin)
  subst y
  exact edges _ (mem_toLeft.mp (hx xin)) _ (mem_toLeft.mp hp)

theorem network_size (m k b h f : ℕ) (km : k ≤ m) (kh : k ≤ h) (bk : b*k ≤ f)
    (room : (b+1)*(m-k) ≤ f) : Fintype.card (Network m k b h f) = h+2*f := by
  simp only [Network,Vertex,LeftPart,RightPart,Isolated,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin]
  have dist : b*m = b*(m-k)+b*k := by rw [← Nat.mul_add,Nat.sub_add_cancel km]
  rw [Nat.add_mul,Nat.one_mul] at room ⊢
  rw [Nat.mul_comm m b]
  omega

/-- Reduction to failure of the reachability condition, for every admissible
choice of the padding parameters. -/
theorem reduction {m k h f : ℕ} (B : Fin m → Fin m → Prop)
    (positive : 0 < k) (km : k ≤ m) (kh : k ≤ h) (hf : h ≤ f)
    (sizeTwins : (m-k+1)*k ≤ f) (room : (m-k+2)*(m-k) ≤ f) :
    Biclique B k ↔ Fails (network B k (m-k+1) h f) h f := by
  let b := m-k+1
  have cnt := network_size m k b h f km kh sizeTwins room
  rw [separator _ _ _ cnt]
  exact ⟨fun hB => rect_shores (padded_forward kh sizeTwins hf hB),
    fun hs => padded_backward km kh sizeTwins rfl (shores_rect (lt_of_lt_of_le positive kh) hs)⟩

/-- Fixed rational fault fraction p/q. The construction has exactly q(m+1)²
vertices and fault budget p(m+1)². The requested fraction is therefore exact. -/
theorem fixed_fraction {m k p q : ℕ} (B : Fin m → Fin m → Prop)
    (positive : 0 < k) (km : k ≤ m) (low : q ≤ 3*p) (high : 2*p < q) :
    let t := (m+1)^2
    let h := (q-2*p)*t
    let f := p*t
    Fintype.card (Network m k (m-k+1) h f) = q*t ∧
      (Biclique B k ↔ Fails (network B k (m-k+1) h f) h f) := by
  let t := (m+1)^2
  have pt : 0 < p := by omega
  have ht : 0 < q-2*p := by omega
  have hh : q-2*p ≤ p := by omega
  have ksq : k ≤ t := by dsimp [t]; nlinarith [Nat.zero_le (m*m)]
  have lt1 : t ≤ p*t := by simpa using Nat.mul_le_mul_right t pt
  have lt2 : t ≤ (q-2*p)*t := by simpa using Nat.mul_le_mul_right t ht
  have kh : k ≤ (q-2*p)*t := ksq.trans lt2
  have hf := Nat.mul_le_mul_right t hh
  have twins : (m-k+1)*k ≤ p*t := by
    apply le_trans _ lt1
    unfold t
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have room : (m-k+2)*(m-k) ≤ p*t := by
    apply le_trans _ lt1
    unfold t
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_,reduction B positive km kh hf twins room⟩
  change Fintype.card (Network m k (m-k+1) ((q-2*p)*t) (p*t)) = q*t
  rw [network_size _ _ _ _ _ km kh twins room]
  have total : q = (q-2*p)+2*p := by omega
  conv_rhs => rw [total, Nat.add_mul, Nat.mul_assoc]

/-- This specialization leaves the honest-set parameter equal to the requested
balanced biclique size. -/
theorem parameter_preserved {m k : ℕ} (B : Fin m → Fin m → Prop) (pos : 0 < k) (bound : k ≤ m) :
    let f := max k (max ((m-k+1)*k) ((m-k+2)*(m-k)))
    Biclique B k ↔ Fails (network B k (m-k+1) k f) k f :=
  reduction B pos bound le_rfl (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))

/-- The supplied partition is always a partition into two synchronous cliques.
The isolated vertices of the slow graph are placed with the right shore. -/
theorem two_cliques {m k b h f} (B : Fin m → Fin m → Prop)
    (u v : Network m k b h f) (ne : u ≠ v) (same : u.isLeft = v.isLeft) :
    network B k b h f u v := by
  refine ⟨ne,?_⟩
  cases u with
  | inl l => cases v with
    | inl l' => exact id
    | inr q => cases same
  | inr q => cases v with
    | inl l => cases same
    | inr s => cases q <;> cases s <;> exact id

end
end GranularTopology
