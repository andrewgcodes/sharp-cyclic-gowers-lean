import OrdersSharp
import OrdersDescentProjectionSharp

/-! Sharp Haar projection at every order, including the full
filtration profile and the sum of the rational tensor ranks. -/
noncomputable section
namespace Cyclic.Orders
open Nil MeasureTheory Module
open scoped Classical
set_option autoImplicit false

theorem sharp_projection (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Nil.Model d), G.step = s-1 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : G.Space → ℂ,
      AEStronglyMeasurable f G.haar → (∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) →
      δ^(2^s:ℕ) ≤ ‖G.meanCube s f‖ →
      ∃ (K : Subgroup G.Point) (_ : K.Normal) (W : Submodule ℚ (VecQ d)),
        G.ideal W ∧ IsClosed (K : Set G.Point) ∧ IsConnected (K : Set G.Point) ∧
        CompactSpace (K ⧸ G.lattice.comap K.subtype) ∧
        DiscreteTopology (quotientLattice G K) ∧ CompactSpace ((G.Point ⧸ K) ⧸ quotientLattice G K) ∧
        Continuous (quotientProj G K) ∧ Function.Surjective (quotientProj G K) ∧
        (∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W) ∧
        (∃ E : (G.Point ⧸ K) ≃ₜ (Vec d ⧸ realSpace W),
          ∀ x, E (QuotientGroup.mk (G.ofVec x)) = Submodule.Quotient.mk (G.log x)) ∧
        G.Profile W (fun i => ⌊(C:ℝ) * Real.logb 2 (2/δ)^(s-1-i)⌋₊) ∧
        G.JointCost W ⌊(C:ℝ) * Real.logb 2 (2/δ)^(s-2)⌋₊ ∧
        (finrank ℝ (Vec d ⧸ realSpace W) : ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        G.Factor W ∧ (δ/2)^C ≤ ∫ x, ‖G.haar[f | quotientSigma G K] x‖^2 ∂G.haar := by
  have h := haar_projection_exact (s-1) (haar_profile _ (by omega))
  rw [show s-1+1 = s by omega] at h
  exact h

#print axioms sharp_projection
end Cyclic.Orders
end
