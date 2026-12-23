import OrdersGowersDualBounds
import OrdersPartnersConditional

/-! The continuous dual of a cube readout, normalized by Haar
probability, with its translation character and marked-slot bounds. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


theorem dual_exists (a : ℕ) (ha : 1 ≤ a) (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1) :
    ∃ D : G.Readout, (∀ x, ‖D x‖ ≤ 1) ∧
      (∀ B : G.Readout, G.pairing B D =
        G.mixed a (fun w => if w = ∅ then ⇑B else ⇑F)) ∧
      ∀ (z : Vec d) (c : ℂ), (∀ x, F (G.leftAction z x) = c*F x) → ‖c‖ = 1 →
        ∀ x, D (G.leftAction z x) = c*D x := by
  have hv := G.vertex_lifts a ∅
  have he := G.dualFn_continuous a F
  obtain ⟨D,hD,h⟩ := hv.average he (G.dualFn_unit a hf)
  refine ⟨D,hD,G.dual_conditional a h,?_⟩
  intro z c hz hc
  exact h.transform hv.cont he (G.diagonal_preserving a z) z (fun _ => rfl)
    (G.dualFn_action a ha hz hc)

#print axioms dual_exists
#print axioms dual_pairing
#print axioms dual_self
#print axioms dual_bound
#print axioms dual_lower

end Cyclic.Orders.Nil.Model
end
