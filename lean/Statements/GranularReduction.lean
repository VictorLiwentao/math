module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

section

namespace GranularTopology
open Finset
open Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices reachable in the synchronous graph after deleting the faulty set. -/
def reached (S : V → V → Prop) (F A : Finset V) : Finset V :=
  univ.filter (fun v => v ∉ F ∧ ∃ a ∈ A,
    Relation.ReflTransGen (fun u w => u ∉ F ∧ w ∉ F ∧ S u w) a v)

def Fails (S : V → V → Prop) (h f : ℕ) : Prop :=
  ∃ F A : Finset V, F.card = f ∧ A.card = h ∧ Disjoint F A ∧
    (reached S F A).card ≤ f

def Shores (S : V → V → Prop) (h f : ℕ) : Prop :=
  ∃ X Y : Finset V, Disjoint X Y ∧ h ≤ X.card ∧ h ≤ Y.card ∧
    X.card+Y.card = h+f ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ S x y

theorem separator (S : V → V → Prop) (h f : ℕ) (count : Fintype.card V = h+2*f) :
    Fails S h f ↔ Shores S h f := by
  classical
  constructor
  · rintro ⟨F,A,fc,ac,dis,small⟩
    let X := reached S F A
    let Y := (F ∪ X)ᶜ
    have memX (x : V) : x ∈ X ↔ x ∉ F ∧ ∃ a ∈ A,
        Relation.ReflTransGen (fun u w => u ∉ F ∧ w ∉ F ∧ S u w) a x := by simp [X,reached]
    have fdis : Disjoint F X := Finset.disjoint_left.mpr fun x hx xmem => (memX x).1 xmem |>.1 hx
    have included : A ⊆ X := fun x hx => (memX x).2
      ⟨fun xf => Finset.disjoint_left.mp dis xf hx,x,hx,.refl⟩
    have cx : h ≤ X.card := ac ▸ Finset.card_le_card included
    have cy : Y.card = Fintype.card V - (f+X.card) := by
      simp only [Y,Finset.card_compl,Finset.card_union_of_disjoint fdis,fc]
    change X.card ≤ f at small
    refine ⟨X,Y,?_,cx,by omega,by omega,?_⟩
    · exact Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_compl.mp hy) (mem_union_right _ hx))
    · intro x hx y hy xy
      obtain ⟨xf,a,ha,path⟩ := (memX x).1 hx
      have outside := Finset.mem_compl.mp hy
      have yf : y ∉ F := fun mem => outside (mem_union_left _ mem)
      exact outside (mem_union_right _ ((memX y).2 ⟨yf,a,ha,path.tail ⟨xf,yf,xy⟩⟩))
  · rintro ⟨X,Y,dis,cx,cy,amount,noedge⟩
    let F := (X ∪ Y)ᶜ
    obtain ⟨A,ax,ac⟩ := Finset.exists_subset_card_eq cx
    have inside : reached S F A ⊆ X := by
      intro v hv
      obtain ⟨_,a,ha,path⟩ := (mem_filter.mp hv).2
      have stay {w : V} (steps : Relation.ReflTransGen (fun u z => u ∉ F ∧ z ∉ F ∧ S u z) a w) :
          w ∈ X := by
        induction steps with
        | refl => exact ax ha
        | @tail u t _ edge ih =>
          have together : t ∈ X ∪ Y := by
            by_contra hw
            exact edge.2.1 (Finset.mem_compl.mpr hw)
          exact (mem_union.mp together).resolve_right (fun wy => noedge u ih t wy edge.2.2)
      exact stay path
    refine ⟨F,A,?_,ac,?_,(Finset.card_le_card inside).trans (by omega)⟩
    · simp only [F,Finset.card_compl,Finset.card_union_of_disjoint dis,amount,count]
      omega
    · exact Finset.disjoint_left.mpr (fun a hf ha => (Finset.mem_compl.mp hf) (mem_union_left _ (ax ha)))

end
end GranularTopology

end

section

namespace GranularTopology
open Finset
open Classical
noncomputable section
variable {L R J : Type}

abbrev Vertex (L R J : Type) := L ⊕ (R ⊕ J)
def left (x : L) : Vertex L R J := Sum.inl x
def right (y : R) : Vertex L R J := Sum.inr (Sum.inl y)

def slow (E : L → R → Prop) : Vertex L R J → Vertex L R J → Prop :=
  Sum.elim (fun l => Sum.elim (fun _ => False) (Sum.elim (fun r => E l r) (fun _ => False)))
    (Sum.elim (fun r => Sum.elim (fun l => E l r) (fun _ => False)) (fun _ _ => False))

def sync (E : L → R → Prop) (u v : Vertex L R J) := u ≠ v ∧ ¬slow E u v

theorem slow_symm {E : L → R → Prop} {u v : Vertex L R J} (h : slow E u v) : slow E v u := by
  cases u with
  | inl l => cases v with
             | inl z => exact h
             | inr q => cases q <;> exact h
  | inr q =>
    cases q <;> cases v with
    | inl z => exact h
    | inr q => cases q <;> exact h

def Rect (E : L → R → Prop) (h f : ℕ) : Prop :=
  ∃ A : Finset L, ∃ B : Finset R, h ≤ A.card ∧ h ≤ B.card ∧
    A.card+B.card=h+f ∧ ∀ a ∈ A, ∀ b ∈ B, E a b

variable [Fintype L] [Fintype R] [Fintype J]
variable [DecidableEq L] [DecidableEq R] [DecidableEq J]

theorem rect_shores {E : L → R → Prop} {h f : ℕ} (rect : Rect E h f) :
    Shores (sync (J := J) E) h f := by
  classical
  obtain ⟨A,B,ha,hb,amount,across⟩ := rect
  let il : L ↪ Vertex L R J := Function.Embedding.inl
  let ir : R ↪ Vertex L R J := Function.Embedding.inl.trans Function.Embedding.inr
  refine ⟨A.map il,B.map ir,?_,by simpa using ha,by simpa using hb,by simpa using amount,?_⟩
  · apply Finset.disjoint_left.mpr
    rintro u hu hv
    rcases Finset.mem_map.mp hu with ⟨x,_,rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y,_,bad⟩
    cases bad
  · rintro u hu v hv edge
    rcases Finset.mem_map.mp hu with ⟨a,ha,rfl⟩
    rcases Finset.mem_map.mp hv with ⟨b,hb,rfl⟩
    exact edge.2 (across a ha b hb)

theorem oriented {E : L → R → Prop} {X Y : Finset (Vertex L R J)} {h f : ℕ}
    (cx : h ≤ X.card) (cy : h ≤ Y.card) (amount : X.card+Y.card=h+f)
    (cross : ∀ x ∈ X, ∀ y ∈ Y, slow E x y)
    {l : L} {r : R} (hx : left l ∈ X) (hy : right r ∈ Y) : Rect E h f := by
  classical
  let A := X.toLeft
  let B := Y.toRight.toLeft
  have noXR : X.toRight = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro z hz
    have a := cross _ (Finset.mem_toRight.mp hz) _ hy
    cases z <;> exact a)
  have noYL : Y.toLeft = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro z hz
    exact cross _ hx _ (Finset.mem_toLeft.mp hz))
  have noYJ : Y.toRight.toRight = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro z hz
    exact cross _ hx _ (Finset.mem_toRight.mp (Finset.mem_toRight.mp hz)))
  have xa := Finset.card_toLeft_add_card_toRight (u := X)
  have ya := Finset.card_toLeft_add_card_toRight (u := Y)
  have yb := Finset.card_toLeft_add_card_toRight (u := Y.toRight)
  simp only [noXR,card_empty,add_zero] at xa
  simp only [noYL,card_empty,zero_add] at ya
  simp only [noYJ,card_empty,add_zero] at yb
  refine ⟨A,B,?_,?_,?_,fun a ha b hb => cross _ (mem_toLeft.mp ha) _ (mem_toRight.mp (mem_toLeft.mp hb))⟩
  · simpa only [A,xa] using cx
  · simpa only [B,yb,ya] using cy
  · simpa only [A,B,xa,yb,ya] using amount

theorem shores_rect {E : L → R → Prop} {h f : ℕ} (pos : 0 < h)
    (sh : Shores (sync (J := J) E) h f) : Rect E h f := by
  classical
  obtain ⟨X,Y,dis,cx,cy,amount,absent⟩ := sh
  have cross (x) (hx : x∈X) (y) (hy : y∈Y) : slow E x y := by
    by_contra no
    exact absent x hx y hy ⟨fun e => Finset.disjoint_left.mp dis hx (e ▸ hy),no⟩
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos cx)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos cy)
  have edge := cross a ha b hb
  cases a with
  | inl l => cases b with
    | inl l' => exact False.elim edge
    | inr q => cases q with
      | inl r => exact oriented cx cy amount cross ha hb
      | inr j => exact False.elim edge
  | inr q =>
    cases q with
    | inl r =>
      cases b with
      | inl l => exact oriented cy cx (by omega) (fun x hx y hy => slow_symm (cross y hy x hx)) hb ha
      | inr q => cases q <;> exact False.elim edge
    | inr j => cases b with
      | inl l => exact False.elim edge
      | inr q => cases q <;> exact False.elim edge

end
end GranularTopology

end

section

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

end
