import SharpCoordHaarPerm

/-! Coordinate permutations for points and allowed Boolean monomials. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Finset
set_option autoImplicit false

namespace Cells

def threeEquiv {α : ℕ → Type} {β : Type} (f : ∀ k, α k → β) (w : β → ℕ)
    (hw : ∀ b, 1 ≤ w b ∧ w b ≤ 3) (hi : ∀ k, Function.Injective (f k))
    (hf : ∀ k x, w (f k x) = k) (hs : ∀ b, ∃ y : α (w b), f _ y = b) :
    (α 1 ⊕ α 2 ⊕ α 3) ≃ β := by
  refine Equiv.ofBijective (Sum.elim (f 1) (Sum.elim (f 2) (f 3))) ⟨?_,?_⟩
  · rintro (a|b|c) (u|v|z) he
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at he
    all_goals first
      | exact congrArg Sum.inl (hi 1 he)
      | exact congrArg (fun x => Sum.inr (Sum.inl x)) (hi 2 he)
      | exact congrArg (fun x => Sum.inr (Sum.inr x)) (hi 3 he)
      | have hh := congrArg w he
        simp only [hf] at hh
        omega
  · intro b
    have h := hw b
    have he : w b = 1 ∨ w b = 2 ∨ w b = 3 := by omega
    have hb := hs b
    rcases he with e|e|e <;> rw [e] at hb <;> obtain ⟨x,hx⟩ := hb
    · exact ⟨.inl x,hx⟩
    · exact ⟨.inr (.inl x),hx⟩
    · exact ⟨.inr (.inr x),hx⟩

end Cells

variable {d : ℕ} (G : Model d)

def pointIndex : (Fin (count G 1) ⊕ Fin (count G 2) ⊕ Fin (count G 3)) ≃ Fin d :=
  Cells.threeEquiv (α := fun k => Fin (count G k)) (fun k i => (place G k i).val) G.w
    (fun i => ⟨G.positive i,G.degree i⟩)
    (fun k _ _ h => (place G k).injective (Subtype.ext h))
    (fun k i => (place G k i).property)
    (fun i => ⟨(place G (G.w i)).symm ⟨i,rfl⟩,by simp⟩)

def row (k : ℕ) (x : Torus d) : Torus (count G k) := fun i => x (place G k i).val
lemma row_rep (k : ℕ) (x : Torus d) : Ext.rep (row G k x) = part G k (Ext.rep x) := rfl

theorem preserving_rows :
    MeasurePreserving (fun x : Torus d => (row G 1 x,row G 2 x,row G 3 x)) (haar d)
      ((haar (count G 1)).prod ((haar (count G 2)).prod (haar (count G 3)))) :=
  Cells.split3 (pointIndex G)

abbrev Label (k : ℕ) := Coeff k × Fin (count G k)

def cubeKey (k : ℕ) (q : Label G k) : Fin (Sampling.dim G 4) :=
  Sampling.key G 4 (place G k q.2).val
    ⟨q.1.val,by rw [(place G k q.2).property]; exact q.1.property⟩

lemma cubeKey_wt (k : ℕ) (q : Label G k) : Sampling.wt G 4 (cubeKey G k q) = k := by
  rw [cubeKey,Sampling.wt_key,(place G k q.2).property]

lemma cubeKey_inj (k : ℕ) : Function.Injective (cubeKey G k) := by
  intro q s he
  have h := congrArg (Sampling.order G 4) he
  simp only [cubeKey,Sampling.order_key] at h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun a : Sampling.Index G 4 => a.2.val) h
  · apply (place G k).injective
    apply Subtype.ext
    exact congrArg Sigma.fst h

private lemma key_eq {i j : Fin d} {u : Sampling.Terms 4 (G.w i)}
    {v : Sampling.Terms 4 (G.w j)} (hi : i = j) (h : u.val = v.val) :
    Sampling.key G 4 i u = Sampling.key G 4 j v := by
  subst j
  rw [show u = v from Subtype.ext h]

lemma cubeKey_exists (b : Fin (Sampling.dim G 4)) :
    ∃ x : Label G (Sampling.wt G 4 b), cubeKey G _ x = b := by
  revert b
  apply Sampling.all_keys
  intro i s
  rw [Sampling.wt_key]
  refine ⟨(s,(place G (G.w i)).symm ⟨i,rfl⟩),?_⟩
  unfold cubeKey
  apply key_eq
  · simp
  · rfl

def maskIndex : (Label G 1 ⊕ Label G 2 ⊕ Label G 3) ≃ Fin (Sampling.dim G 4) :=
  Cells.threeEquiv (α := Label G) (cubeKey G) (Sampling.wt G 4)
    (fun _ => ⟨G.positive _,G.degree _⟩) (cubeKey_inj G) (cubeKey_wt G) (cubeKey_exists G)

def cubeRow (k : ℕ) (u : Torus (Sampling.dim G 4)) : Mask k (count G k) :=
  fun s j => u (cubeKey G k (s,j))

theorem preserving_cubeRows :
    MeasurePreserving (fun x => (cubeRow G 1 x,cubeRow G 2 x,cubeRow G 3 x))
      (haar (Sampling.dim G 4))
      ((maskMeasure 1 (count G 1)).prod
        ((maskMeasure 2 (count G 2)).prod (maskMeasure 3 (count G 3)))) :=
  ((Cells.curry _ _).prod ((Cells.curry _ _).prod (Cells.curry _ _))).comp
    (Cells.split3 (maskIndex G))

lemma part_decode (k : ℕ) (x : Torus (Sampling.dim G 4)) (w : Vtx) :
    part G k (Sampling.decode G 4 (Ext.rep x) w) = realMask (cubeRow G k x) w := by
  funext j
  rw [part_apply,Sampling.decode,realMask,Finset.sum_apply]
  let i := place G k j
  let e : Sampling.Terms 4 (G.w i.val) ≃ Coeff k :=
    Equiv.subtypeEquivRight fun s => by rw [i.property]
  apply Fintype.sum_equiv e
  intro s
  have he : (e s).val = s.val := rfl
  have hk : cubeKey G k (e s,j) = Sampling.key G 4 i.val s := rfl
  by_cases h : s.val ⊆ w
  · rw [if_pos (by rwa [he]),mono,if_pos h,mul_one]
    change Ext.rep x _ = Ext.rep (cubeRow G k x (e s)) j
    simp only [Ext.rep,cubeRow,hk]
    rfl
  rw [if_neg (by rwa [he]),mono,if_neg h,mul_zero]
  rfl

#print axioms preserving_rows
#print axioms preserving_cubeRows
#print axioms part_decode
end Cyclic.Sharp.Vertical
