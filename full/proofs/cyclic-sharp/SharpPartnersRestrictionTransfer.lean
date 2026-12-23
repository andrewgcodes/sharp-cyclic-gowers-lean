import SharpPartnersRestrictionDefs

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

open UnitAddTorus

/-- The concrete scalar inequality after transport. The torus has any
dimension and the base law may have infinite total mass. -/
def Transfer : Prop :=
  ∀ {d m r s n : ℕ} {M : Mat d m} {A : Mat r m} {P : Z d → Cover d m → ℝ}
    {Q : Cover d m → ℂ} {B : Set (Ext M)},
    Data M P Q → ∀ e : Ext M ≃+ Ext A × Torus s,
    MeasurePreserving e (Ext.μ M) ((Ext.μ A).prod (haar s)) → Measurable e.symm →
    MeasurableSet B → Ext.μ M B ≠ ⊤ → (Ext.μ M).real B ≤ (2:ℝ)^n →
    (∀ y, Restriction.fibre (haar s) (e.symm ⁻¹' B) y = 0 ∨
      eps n ≤ Restriction.fibre (haar s) (e.symm ⁻¹' B) y) →
    eps n ^ 2 ≤ (Signal.pairing (Ext.μ M) (J Q) B).re →
    eps (9*n) ≤ ∫ t, ∫ q, ‖Signal.S (Ext.μ M) (J Q) (e.symm (0,t)) q‖^2
      ∂(Ext.μ M).prod (Ext.μ M) ∂haar s

lemma simplify_cost (n : ℕ) :
    eps n * (eps n ^ 2) ^ 2 / ((2:ℝ)^n)^4 = eps (9*n) := by
  rw [mul_comm 9 n, Star.eps_multiple,eps]
  field_simp

theorem of_transfer (hgen : Thick.GeneralStatement) (ht : Transfer) : RestrictionStatement := by
  obtain ⟨C,hC,h⟩ := hgen
  have hle : C ≤ 9*C := by omega
  refine ⟨9*C,hC.trans hle,?_⟩
  intro d m n M P Q T V hn hr hv hsum hle' hT he hmix
  obtain ⟨W,hW,hRank,hrows,hB⟩ := h M (value M Q) T V hn hr hv.value_meas
    hv.frame.one hsum hle' hv.square_base hT hmix
  rw [Split.freq_rank] at hRank
  refine ⟨W,hW,hRank.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) _),hrows,?_⟩
  intro u
  obtain ⟨A,e,hp,hp',hk,_,B,hb,hfin,_,hu,hl,hf⟩ := hB u
  rw [← funext he] at hl
  have hs := hv.direct_pairing hb (Star.eps_nonneg _) hl
  have hout := ht hv e hp hp'.measurable hb hfin hu hf hs
  rw [← mul_assoc] at hout
  simp_rw [hk] at hout
  exact hout

#print axioms of_transfer

end Cyclic.Sharp.Lifted
end
