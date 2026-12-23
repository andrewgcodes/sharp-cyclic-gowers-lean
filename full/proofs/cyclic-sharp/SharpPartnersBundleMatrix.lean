import SharpPartnersBundle
import SharpGowersMatrix
import SharpNetworkDiscrete

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false
namespace Bundle
variable {k r n : ℕ} {G : Type} [AddCommGroup G] {τ : Z k →+ G}

open scoped InnerProductSpace
open Euclid MatrixCoeff

/-- Projective unit-vector families may be weakly measurable and the
Haar measure of the parameter group may be infinite. The projection
of a nonzero cocycle controls its rank. Any second projection killing
the cocycle also gives a discrete family carrying positive mass. -/
theorem matrix_capture :
    ∃ C : ℕ, ∀ {k n : ℕ} {G : Type} [AddCommGroup G] [MeasurableSpace G]
      [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSingletonClass G]
      {τ : Z k →+ G} {m : Measure G} [SFinite m] [m.IsAddLeftInvariant] [m.IsNegInvariant]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      {w : Bundle τ → ℝ},
      2 ≤ n → Measurable w → Integrable w (μ τ m) → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ 1) → (∫ x, w x ∂μ τ m) ≤ 1 → eps n ≤ (∫ x, w x^2 ∂μ τ m) →
      ∀ u : Bundle τ → E, (∀ y, Measurable fun s => ⟪u s,y⟫_ℂ) → (∀ x, ‖u x‖ ≤ 1) →
      (∀ x y, ‖⟪u x,u y⟫_ℂ‖^2 = w (x-y)) →
      (∀ {r : ℕ} (g : G →+ Z r) (P : Matrix (Fin r) (Fin k) ℤ),
        Measurable g → Function.Surjective g → (∀ z, g (τ z) = P *ᵥ z) → P.rank ≤ C*n) ∧
      (∀ {r : ℕ} (g : G →+ Z r), Measurable g → (∀ z, g (τ z) = 0) →
        ∃ W : Finset (Z r), rank W ≤ 1141776*n ∧
          eps (1141776*n) ≤ ∫ x in {x : Bundle τ | g x.label ∈ W}, w x ∂μ τ m) := by
  obtain ⟨C,hC⟩ := rank_bound
  refine ⟨C*8,?_⟩
  intro k n G _ _ _ _ _ τ m _ _ _ E _ _ _ w hn hw hi h₀ h₁ hm hs u hu hb he
  have hc := coupling_weak (μ τ m) hw hi h₀ h₁ hm hs u hu hb he
  have hn' : 2 ≤ 8*n := by omega
  constructor
  · intro r g P hg hsur h
    rw [mul_assoc]
    exact hC hn' (withDensity_absolutelyContinuous _ _) hc g P hg hsur h
  · intro r g hg h
    have hd := measurable_direct τ g h hg
    obtain ⟨W,hW,hv⟩ := hc.discrete_map hn' _ hd
    rw [← mul_assoc] at hW hv
    rw [law,withDensity_apply _ (hd W.measurableSet),
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ h₀),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg h₀)] at hv
    exact ⟨W,hW,hv⟩

#print axioms matrix_capture

end Bundle
end Cyclic.Sharp
end
