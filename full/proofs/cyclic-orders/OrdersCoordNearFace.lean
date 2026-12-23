import OrdersCoordNear

/-! The sharper local statement on an arbitrary (k+1)-face through i.
The coefficient loss is independent of the completed dimension d. -/
noncomputable section
namespace Cyclic.Orders.Near
open Finset Chord
open scoped Classical BigOperators symmDiff
set_option autoImplicit false
variable {d k : ℕ} {V : Type} [AddCommGroup V]

theorem face_restrict_alt (e : Fin (k+1) ↪ Fin d) (i : Word d)
    {f : Word d → V} (hf : low (k+1) f) :
    alt (fun t => f (face e i t)) = 0 := by
  obtain ⟨c,hc,he⟩ := hf
  have hsum (w : Word d) : f w = ∑ s : Word d, if s ⊆ w then c s else 0 := by
    rw [he,← sum_filter]
    congr 1
    ext
    simp
  simp only [alt,hsum,Finset.smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  by_cases hs : k+1 ≤ s.card
  · simp [hc _ hs]
  have hnot : ¬univ.map e ⊆ s := by
    intro h
    exact hs (by simpa using card_le_card h)
  obtain ⟨p,hp,hps⟩ := not_subset.mp hnot
  obtain ⟨j,_,rfl⟩ := mem_map.mp hp
  apply unused _ j
  intro t
  simp only [face_insert i s t hps]

theorem face_restrict_large (e : Fin (k+1) ↪ Fin d) (i : Word d)
    {f : Word d → ℝ} (hf : low (k+1) f) :
    ∃ t : Word (k+1), face e i t ≠ i ∧
      |f i| ≤ ((2:ℝ)^(k+1) - 1) * |f (face e i t)| := by
  let g := fun t => f (face e i t)
  have hg : low (k+1) g := Completion.low_self.mpr (face_restrict_alt e i hf)
  obtain ⟨t,ht,h⟩ := face_large_exact le_rfl hg ∅
  refine ⟨t,?_,?_⟩
  · intro he
    have hz : t.map e = ∅ := symmDiff_eq_left.mp he
    exact ht (by simpa using hz)
  · have he : face e i ∅ = i := by simp [face]
    simpa only [g,he,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using h

theorem face_large_sharp (hd : k+1 ≤ d) {f : Word d → ℝ}
    (hf : low (k+1) f) (i : Word d) :
    ∃ j : Word d, j ≠ i ∧ |f i| ≤ ((2:ℝ)^(k+1) - 1) * |f j| := by
  obtain ⟨t,ht,h⟩ := face_restrict_large (Fin.castLEEmb hd) i hf
  exact ⟨_,ht,h⟩

#print axioms face_restrict_alt
#print axioms face_restrict_large
#print axioms face_large_sharp
end Cyclic.Orders.Near
