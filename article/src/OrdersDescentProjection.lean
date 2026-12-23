import OrdersDescentConditional
import OrdersDescentHaar

/-!
# Intrinsic conditional expectation for every positive filtration length

The subspace is rational in logarithmic coordinates. Its connected normal
subgroup meets the original lattice cocompactly, and that lattice projects
to a discrete cocompact subgroup of the real quotient. Conditional
expectation is taken on the original space with respect to the pullback of
the Borel sigma algebra of this double quotient.
-/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Module
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d k D : ℕ} {G : Model d} {f : G.Space → ℂ} {η : ℝ}

theorem Model.Capture.intrinsic (h : G.Capture f D η) (hη : 0 ≤ η)
    (hf : AEStronglyMeasurable f G.haar) (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) :
    ∃ (K : Subgroup G.Point) (_ : K.Normal) (W : Submodule ℚ (VecQ d)),
      G.ideal W ∧ IsClosed (K : Set G.Point) ∧ IsConnected (K : Set G.Point) ∧
      CompactSpace (K ⧸ G.lattice.comap K.subtype) ∧
      DiscreteTopology (quotientLattice G K) ∧ CompactSpace ((G.Point ⧸ K) ⧸ quotientLattice G K) ∧
      Continuous (quotientProj G K) ∧ Function.Surjective (quotientProj G K) ∧
      (∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W) ∧
      (∃ E : (G.Point ⧸ K) ≃ₜ (Vec d ⧸ realSpace W),
        ∀ x, E (QuotientGroup.mk (G.ofVec x)) = Submodule.Quotient.mk (G.log x)) ∧
      finrank ℝ (Vec d ⧸ realSpace W) ≤ D ∧ G.Factor W ∧
      η^2 ≤ ∫ x, ‖G.haar[f | quotientSigma G K] x‖^2 ∂G.haar := by
  obtain ⟨W,hW,hd,A,hu,hi,hp⟩ := h
  obtain ⟨e,J,_,_,π,hπ,hker,B,hB⟩ := G.factor_readout W hW A hi
  have hk (x) : G.ofVec x ∈ π.kernel ↔ G.log x ∈ realSpace W := (π.mem_kernel x).trans (hker x)
  have hbu (y) : ‖B y‖ ≤ 1 := by
    obtain ⟨x,rfl⟩ := hπ.onto_induced y
    rw [hB]
    exact hu x
  have he : B ∘ hπ.induced = A := funext hB
  rw [← he] at hp
  have hq := quotientProj_quotient G π.kernel
  exact ⟨π.kernel, π.groupMap.normal_ker, W, hW, π.kernel_closed hπ.cont,
    π.connected_kernel hπ.cont, π.kernel_cocompact hπ.cont, π.projected_discrete hπ.cont,
    quotient_compact G π.kernel, hq.continuous, hq.surjective, hk, quotient_chart G π.kernel hk,
    (realSpace_codim W).le.trans hd, G.factor W hW,
    (pow_le_pow_left₀ hη hp 2).trans (hπ.pairing_sq_le_mass hf hb B hbu)⟩

theorem haar_projection (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : G.Space → ℂ,
      AEStronglyMeasurable f G.haar → (∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) →
      δ^(2^(k+1):ℕ) ≤ ‖G.meanCube (k+1) f‖ →
      ∃ (K : Subgroup G.Point) (_ : K.Normal) (W : Submodule ℚ (VecQ d)),
        G.ideal W ∧ IsClosed (K : Set G.Point) ∧ IsConnected (K : Set G.Point) ∧
        CompactSpace (K ⧸ G.lattice.comap K.subtype) ∧
        DiscreteTopology (quotientLattice G K) ∧ CompactSpace ((G.Point ⧸ K) ⧸ quotientLattice G K) ∧
        Continuous (quotientProj G K) ∧ Function.Surjective (quotientProj G K) ∧
        (∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W) ∧
        (∃ E : (G.Point ⧸ K) ≃ₜ (Vec d ⧸ realSpace W),
          ∀ x, E (QuotientGroup.mk (G.ofVec x)) = Submodule.Quotient.mk (G.log x)) ∧
        (finrank ℝ (Vec d ⧸ realSpace W) : ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧ G.Factor W ∧
        (δ/2)^C ≤ ∫ x, ‖G.haar[f | quotientSigma G K] x‖^2 ∂G.haar := by
  obtain ⟨c,hc,H⟩ := haar_measurable k hk
  refine ⟨c*2, by omega, ?_⟩
  intro d G hs δ hδ hu f hf hb h
  obtain ⟨D,hd,hh⟩ := H G hs δ hδ hu f hf hb h
  obtain ⟨K,hK,W,hW,hcl,hcn,hcc,hdis,hco,hc',ho,hkw,hE,hD,hF,hp⟩ :=
    hh.intrinsic (by positivity) hf hb
  have hlog : 1 ≤ Real.logb 2 (2/δ) := (Control.Period.choose_scale hδ hu).1
  have hd' : (D:ℝ) ≤ ((c*2:ℕ):ℝ) * Real.logb 2 (2/δ)^(c*2) :=
    hd.trans (mul_le_mul (Nat.cast_le.mpr (by omega)) (pow_le_pow_right₀ hlog (by omega))
      (pow_nonneg (zero_le_one.trans hlog) _) (Nat.cast_nonneg _))
  rw [← pow_mul] at hp
  exact ⟨K,hK,W,hW,hcl,hcn,hcc,hdis,hco,hc',ho,hkw,hE,(Nat.cast_le.mpr hD).trans hd',hF,hp⟩

#print axioms Model.Capture.intrinsic
#print axioms haar_projection
end Cyclic.Orders.Nil
end
