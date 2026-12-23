import OrdersUnitsHighDefs
import OrdersUnitsMobius
import OrdersCoordHierarchy
import OrdersShortAgreementRates

/-! Renumber a high support by its increasing enumeration. Reinsert
the coefficients by extending by zero in both the vertex and the list
index. Thus the lifted rows use only actual vertices, also when the
cube has coincident vertices. -/
noncomputable section
namespace Cyclic.Orders.Agreement.HighFace
open Finset
open Moments (diff signed)
open scoped Classical
set_option autoImplicit false
variable {k m B : ℕ} {H : Type} [AddCommGroup H]

def restrict (e : Fin m ↪ Fin k) (c : Params k H) : Params m H := (c.1 ∘ e,c.2)

lemma slot_restrict (e : Fin m ↪ Fin k) (c : Params k H) (w : Word m) :
    slot w (restrict e c) = slot (w.map e) c := by
  simp only [restrict,Moments.slot_eq,Function.comp_apply,sum_map]

lemma diff_restrict (u : Word k) (e : Fin m ↪ Fin k) (he : univ.map e = u)
    (c : Params k H) (f : H → ℝ) :
    diff u f c = alt (fun w => f (slot w (restrict e c))) := by
  rw [← he,Moments.diff,Moments.signed_map,Moments.signed_full]
  simp only [slot_restrict]

theorem extend {I J : Type} [Fintype I] [Fintype J] (e : Fin m ↪ Fin k) (c : Params k H)
    (P : I → H → ℝ) (Q : J → H → ℝ) (ι : I ↪ J) (h : ∀ i, Q (ι i) = P i)
    {z : Word m → I → ℤ} (hz : ∀ w i, |z w i| ≤ (2:ℤ)^B) :
    ∃ a : Word k → J → ℤ, (∀ w i, |a w i| ≤ (2:ℤ)^B) ∧
      (∑ w, ∑ i, (z w i:ℝ) * P i (slot w (restrict e c))) =
        ∑ w, ∑ i, (a w i:ℝ) * Q i (slot w c) := by
  let E : Word m × I ↪ Word k × J := (mapEmbedding e).toEmbedding.prodMap ι
  let A : Word k × J → ℤ := Function.extend E (fun p => z p.1 p.2) 0
  have ha (w : Word m) (i : I) : A (E (w,i)) = z w i := E.injective.extend_apply _ _ _
  have off (p : Word k × J) (hp : p ∉ Set.range E) : A p = 0 := Function.extend_apply' _ _ _ hp
  refine ⟨fun w i => A (w,i),?_,?_⟩
  · suffices hA : ∀ p, |A p| ≤ (2:ℤ)^B from fun w i => hA (w,i)
    intro p
    by_cases hp : p ∈ Set.range E
    · obtain ⟨⟨w,i⟩,rfl⟩ := hp
      rw [ha]
      exact hz _ _
    rw [off p hp,abs_zero]
    positivity
  have he := Fintype.sum_of_injective E E.injective
    (fun p => (z p.1 p.2:ℝ) * P p.2 (slot p.1 (restrict e c)))
    (fun p => (A p:ℝ) * Q p.2 (slot p.1 c))
    (fun p hp => by rw [off p hp,Int.cast_zero,zero_mul])
    (by
      rintro ⟨w,i⟩
      rw [ha,slot_restrict]
      change _ = (z w i:ℝ) * Q (ι i) (slot (w.map e) c)
      rw [h])
  simpa only [Fintype.sum_prod_type] using he

lemma insertIndex {I : Type} (r : I → ℕ) [Fintype I] (i : I) :
    ∃ E : Fin (r i) ↪ Fin (Fintype.card (Σ t, Fin (r t))),
      ∀ x, (Fintype.equivFin (Σ t, Fin (r t))).symm (E x) = ⟨i,x⟩ := by
  let T : Fin (r i) ↪ Σ t, Fin (r t) := ⟨fun x => ⟨i,x⟩,by intro x y h; cases h; rfl⟩
  let E := Fintype.equivFin (Σ t, Fin (r t))
  exact ⟨T.trans E.toEmbedding,fun x => E.symm_apply_apply _⟩

#print axioms diff_restrict
#print axioms extend
end Cyclic.Orders.Agreement.HighFace
end
