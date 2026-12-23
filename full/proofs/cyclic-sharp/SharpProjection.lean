import SharpProjectionMass
import SharpControlGeometricFactor
import SharpCoordKernelChart

/-!
# Sharp fourth-order projection on three-step models

The measure is the Haar probability on the nilmanifold. Its fourth
cube law uses the full filtered cube group. The projected function is
the conditional expectation for the pullback of the Borel sigma-algebra
of the displayed quotient. The dimension is taken in logarithmic
coordinates on the quotient group, before dividing by its lattice.
-/
noncomputable section
namespace Cyclic.Sharp
open Coord MeasureTheory Module Transfer
set_option autoImplicit false

theorem haar_projection :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : G.Space → ℂ, AEStronglyMeasurable f G.haar →
      (∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) → δ^16 ≤ ‖Regular.measFourth G f‖ →
      ∃ (K : Subgroup G.Point) (_ : K.Normal) (W : Submodule ℝ (Vec d)),
        IsClosed (K : Set G.Point) ∧ IsConnected (K : Set G.Point) ∧
        CompactSpace (K ⧸ G.lattice.comap K.subtype) ∧
        DiscreteTopology (quotientLattice G K) ∧ CompactSpace ((G.Point ⧸ K) ⧸ quotientLattice G K) ∧
        Continuous (quotientProj G K) ∧ Function.Surjective (quotientProj G K) ∧
        (∀ x, G.ofVec x ∈ K ↔ G.log x ∈ W) ∧
        (∃ E : (G.Point ⧸ K) ≃ₜ (Vec d ⧸ W),
          ∀ x, E (QuotientGroup.mk (G.ofVec x)) = Submodule.Quotient.mk (G.log x)) ∧
        (finrank ℝ (Vec d ⧸ W) : ℝ) ≤ C * Real.logb 2 (2/δ)^2 ∧
        (∃ D : ℕ, (D:ℝ) ≤ C * Real.logb 2 (2/δ)^2 ∧ KernelModel G (fun x => G.ofVec x ∈ K) D) ∧
        (δ/2)^C ≤ ∫ x, ‖G.haar[f | quotientSigma G K] x‖^2 ∂G.haar := by
  obtain ⟨C,hc,H⟩ := Projection.measurable_mass
  refine ⟨C,hc,?_⟩
  intro d G δ hδ hu f hf hb h
  obtain ⟨D,P,hD,hP,hm⟩ := H G δ hδ hu f hf hb h
  obtain ⟨K,hn,hk,hcl,hcn,hcc,hd,ho,hcont,hsur,hs⟩ := hP.geometric_factor
  obtain ⟨K',W,_,hk',hW,hr,he⟩ := hP.quotient_dimension
  have heq : K' = K := by
    apply Subgroup.ext
    intro g
    obtain ⟨x,rfl⟩ := G.ofVec.surjective g
    exact (hk' x).trans (hk x).symm
  subst K'
  rw [hs] at hm
  have hh : (fun x => G.ofVec x ∈ K) = P := funext (fun x => propext (hk x))
  exact ⟨K,hn,W,hcl,hcn,hcc,hd,ho,hcont,hsur,fun x => (hk x).trans (hW x),he,
    (Nat.cast_le.mpr hr).trans hD,⟨D,hD,hh.symm ▸ hP⟩,hm⟩

#print axioms haar_projection
end Cyclic.Sharp
end
