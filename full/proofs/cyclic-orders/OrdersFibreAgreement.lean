import OrdersFibreDefs
import OrdersBinForm

/-! The sparse agreement input, stated independently of the witness
frequency, the smaller analytic arity, and the subsequent decoder. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Gowers.Glue
set_option autoImplicit false

/-- The representative map is total. Its size is controlled only on B.
Since Polynomial is defined on cosets, the representatives on B can
be exactly the lifts supplied by agreement. The degree bound r allows
terminal empty layers, and the real coefficients are unrestricted. -/
def Agreement (r : ℕ) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ (A : X p r → Prop) (q : X p r → ℝ),
      (∀ x, q x ∈ Set.Icc (-1 : ℝ) 2) →
      bit t ≤ Cube.pr (exactCube (d := r+1) A q) →
      ∃ B : X p r → Prop, (∀ x, B x → A x) ∧ bit (t*c) ≤ Cube.pr B ∧
      ∃ d ≤ t^c, ∃ G : Nil.Model d, G.step = r ∧ G.ChartBound ((2:ℝ)^(t^c)) ∧
      ∃ g : X p r → Nil.Vec d, G.Polynomial g ∧
      ∃ F : Nil.Vec d → ℝ, Nil.Bin.Form G r F ∧
        ∀ x, B x → ‖g x‖ ≤ (2:ℝ)^(t^c) ∧ ∃ z : ℤ, q x - F (g x) = z

end Cyclic.Orders.Fibre
end
