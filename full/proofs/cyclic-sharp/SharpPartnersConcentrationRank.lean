import SharpPartnersConcentrationCore
import SharpNetworkProjection

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

open Module

/-- Concentration on the active extension. The captured subspace is
reduced to the span of the actual occupied labels and the columns of M. -/
theorem concentration :
    ∃ C : ℕ, ∀ {a d n : ℕ} {M : Matrix (Fin a) (Fin d) ℤ}
      {p : Ext M → ℝ} {I : Param (Ext M) → ℂ}, 2 ≤ n → Base (Ext.μ M) p → Measurable I →
      (∀ᵐ z ∂law (Ext.μ M), ‖I z‖ ≤ bound p z) →
      eps n ≤ (∫ z, I z ∂law (Ext.μ M)).re → Hereditary (Ext.μ M) p I →
      ∀ R : Ext M → Ext M → Prop,
      (∀ᵐ z ∂law (Ext.μ M), ¬R z.1 (z.1+z.2.1) → ‖I z‖ ≤ eps (4*n)*bound p z) →
      ∃ (η : Ext M) (U : Submodule ℚ (VecQ a)) (D : Set (Ext M)),
        Ext.columnSpace M ≤ U ∧ finrank ℚ U ≤ C*n ∧ MeasurableSet D ∧
        eps (C*n) ≤ (∫ x in D, p x ∂Ext.μ M) ∧
        (∀ x ∈ D, R x η ∧ rat x.label ∈ U) ∧
        (∀ S ⊆ D, MeasurableSet S → eps (n+1)*(∫ x in S, p x ∂Ext.μ M) ≤
          signed (Ext.μ M) I S) ∧
        U = Ext.columnSpace M ⊔ Submodule.span ℚ ((fun x : Ext M => rat x.label) '' D) := by
  obtain ⟨c,hc⟩ := Ext.combined_capture
  refine ⟨(c+142722)*captureCost,?_⟩
  intro a d n M p I hn hp hI hb he hh R hedge
  obtain ⟨η,S,ν,hS,_,hR,hν,hl⟩ := second_coupling hn hp hI hb he hh R hedge
  have hcost : 2 ≤ captureCost*n := hn.trans (Nat.le_mul_of_pos_left n (by decide))
  obtain ⟨U,h₁,h₂,h₃⟩ := hc hcost (withDensity_absolutelyContinuous _ _) hν
  let A := {x : Ext M | rat x.label ∈ U}
  let D := A ∩ S
  let W := Ext.columnSpace M ⊔ Submodule.span ℚ ((fun x : Ext M => rat x.label) '' D)
  have hA : MeasurableSet A := by
    have h : MeasurableSet {v : Z a | rat v ∈ U} := Set.to_countable _ |>.measurableSet
    exact Ext.measurable_label M h
  have hD : D ⊆ S := Set.inter_subset_right
  have hw : W ≤ U := by
    apply sup_le h₁
    apply Submodule.span_le.mpr
    rintro v ⟨x,hx,rfl⟩
    exact hx.1
  refine ⟨η,W,D,le_sup_left,(Submodule.finrank_mono hw).trans (h₂.trans ?_),hA.inter hS,
    le_trans ?_ (retained_density hp hS hA h₃),?_,?_,rfl⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · apply antitone_eps
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · exact fun x hx => ⟨hR x (hD hx),
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_image_of_mem _ hx))⟩
  · exact fun B h hs => hl B (h.trans hD) hs

#print axioms concentration

end Cyclic.Sharp.Star
end
