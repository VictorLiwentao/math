module

public import SolvedProblems.KromaticPalettes

@[expose] public section
namespace KromaticBridge
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

def Atom.rename (e : A≃A) : Atom A B → Atom A B
  | .pure s t => .pure (s.map e.toEmbedding) t
  | .both => .both

theorem Atom.rename_l (e : A≃A) (a : Atom A B) : (a.rename e).left=a.left.map e.toEmbedding := by
  cases a <;> simp [Atom.rename,Atom.left]
theorem Atom.rename_r (e : A≃A) (a : Atom A B) : (a.rename e).right=a.right := by
  cases a <;> rfl
theorem Atom.rename_b (e : A≃A) (a : Atom A B) : a.rename e=.both ↔ a=.both := by
  cases a <;> simp [Atom.rename]
theorem Atom.rename_deg (e : A≃A) (a : Atom A B) : (a.rename e).degree=a.degree := by
  cases a <;> simp [Atom.rename,Atom.degree]
theorem Atom.rename_inv (e : A≃A) (a : Atom A B) : (a.rename e).rename e.symm=a := by
  cases a <;> simp [Atom.rename,Finset.map_map]

def full {m} (p : Fin m→Atom A B) := ∀ x : A, ∃ i, x∈(p i).left

theorem full_renamed {m} (e : A≃A) (p : Fin m→Atom A B) :
    full (fun i => (p i).rename e) ↔ full p := by
  constructor
  · intro h x; obtain ⟨i,hi⟩ := h (e x)
    refine ⟨i,?_⟩
    simpa [Atom.rename_l] using hi
  · intro h x; obtain ⟨i,hi⟩ := h (e.symm x)
    exact ⟨i,by rw [Atom.rename_l]; exact Finset.mem_map.mpr ⟨_,hi,e.apply_symm_apply x⟩⟩

noncomputable def transfer {m} (e : A≃A) (p : Fin m→Atom A B) : Fin m→Atom A B := by
  classical
  exact if full p then p else fun i => (p i).rename e

theorem transfer_back {m} (e : A≃A) (p : Fin m→Atom A B) :
    transfer e.symm (transfer e p)=p := by
  classical
  by_cases h : full p
  · simp [transfer,h]
  · simp [transfer,h,full_renamed,Atom.rename_inv]

theorem transfer_ok {G : SimpleGraph A} {H : SimpleGraph B} {u v} {m} {w : Fin m→ℕ} {p : Fin m→Atom A B}
    (e : A≃A) (del : ∀ x≠u, ∀ y≠u, G.Adj (e x) (e y) ↔ G.Adj x y)
    (h : suitable G H u v w p) : suitable G H (e u) v w (transfer e p) := by
  classical
  obtain ⟨ok,lc,rc,wt⟩ := h
  by_cases all : full p
  · simp only [transfer,if_pos all]
    exact ⟨ok,fun x => (all x).imp (fun i hi => Or.inl hi),rc,wt⟩
  · simp only [transfer,if_neg all]
    have absent i : u∉(p i).left := by
      intro hei
      apply all
      intro x
      obtain ⟨j,hr|hr⟩ := lc x
      · exact ⟨j,hr⟩
      · exact ⟨i,hr.2 ▸ hei⟩
    refine ⟨?_,?_,?_,fun i => (Atom.rename_deg _ _).trans (wt i)⟩
    · intro i
      specialize ok i
      specialize absent i
      change ((p i).rename e).admissible G H
      cases ha : p i with
      | both => trivial
      | pure s t =>
        rw [ha] at ok absent
        obtain ⟨hs,ht,emp⟩ := ok
        refine ⟨?_,ht,?_⟩
        · intro x hx y hy
          obtain ⟨a,aa,rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨b,bb,rfl⟩ := Finset.mem_map.mp hy
          exact fun adj => hs _ aa _ bb ((del a (fun eq => absent (eq ▸ aa)) b (fun eq => absent (eq ▸ bb))).mp adj)
        · rcases emp with rfl|rfl <;> simp
    · intro x
      obtain ⟨i,hy|hy⟩ := lc (e.symm x)
      · exact ⟨i,Or.inl (by rw [Atom.rename_l]; exact Finset.mem_map.mpr ⟨_,hy,e.apply_symm_apply x⟩)⟩
      · exact ⟨i,Or.inr ⟨(Atom.rename_b _ _).mpr hy.1,(e.apply_symm_apply x).symm.trans (congrArg e hy.2)⟩⟩
    · intro y
      obtain ⟨i,hi⟩ := rc y
      exact ⟨i,by simpa [Atom.rename_r,Atom.rename_b] using hi⟩

noncomputable def matchPalettes (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B)
    (e : A≃A) (del : ∀ x≠u, ∀ y≠u, G.Adj (e x) (e y) ↔ G.Adj x y) {m} (w : Fin m→ℕ) :
    Palettes G H u v w ≃ Palettes G H (e u) v w := by
  have inv (x) (hx : x≠e u) (y) (hy : y≠e u) : G.Adj (e.symm x) (e.symm y) ↔ G.Adj x y := by
    simpa using (del (e.symm x) (fun h => hx ((e.apply_symm_apply x).symm.trans (congrArg e h)))
      (e.symm y) (fun h => hy ((e.apply_symm_apply y).symm.trans (congrArg e h)))).symm
  exact
    { toFun := fun p => ⟨_,transfer_ok e del p.2⟩
      invFun := fun p => ⟨transfer e.symm p.val,by simpa only [Equiv.symm_apply_apply] using transfer_ok e.symm inv p.2⟩
      left_inv := fun p => Subtype.ext (transfer_back e p.val)
      right_inv := fun p => Subtype.ext (transfer_back e.symm p.val) }

/-- Moving the missing edge between vertices with isomorphic deletion
graphs preserves every monomial coefficient of the Kromatic function. -/
theorem equal_of_deletions (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B)
    (e : A≃A) (del : ∀ x≠u, ∀ y≠u, G.Adj (e x) (e y) ↔ G.Adj x y) {m} (w : Fin m→ℕ) :
    kromatic (nearGraph G H u v) w = kromatic (nearGraph G H (e u) v) w := by
  let eq := matchPalettes G H u v e del w
  exact Nat.card_congr ((paletteEquiv G H u v w).trans (eq.trans (paletteEquiv G H (e u) v w).symm))

end KromaticBridge
