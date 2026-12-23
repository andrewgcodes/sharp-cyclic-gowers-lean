import OrdersNetworkFlatBridge
import OrdersPartnersFlat

/-! Sampling in a central torus frame. The period may depend on
the frame and readout, whereas the rank and mass estimates use a
single constant chosen before both dimensions. -/

noncomputable section
namespace Cyclic.Orders.Nil.Flat
open MeasureTheory Finset Module
open Sharp (Torus Z eps haar rationalMass)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s d r M n : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}

theorem capture (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d r : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}
      (_A : Frame G N r) (F : G.Readout), 2 ≤ n → (∀ x, ‖F x‖ ≤ 1) →
      eps n ≤ ‖G.meanCube s F‖ →
      G.Capture F (finrank ℚ (VecQ d ⧸ N)+C*n^C) (eps (C*n)) := by
  obtain ⟨C,hC,H⟩ := capture_of_integral s hs
  refine ⟨C,hC,?_⟩
  intro n d r G N A F hn hf h
  refine H A F hn hf ?_
  intro M _ p
  change eps (2*2^s) * eps n ≤ ‖∫ q, Toral.mixed ((haar r).prod (Toral.finiteHaar (ZMod M)))
    s (test A F p q) ∂G.haarCubes s‖
  rw [integral_mixed s M A F p hf]
  exact window_bound s M hs F h

#print axioms capture
end Cyclic.Orders.Nil.Flat
end
