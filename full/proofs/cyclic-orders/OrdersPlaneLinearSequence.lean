import OrdersPlaneLinear

/-! The same loss estimates hold for all three stages at once.
At the smallest permitted gap, every resulting side and order
has a uniform linear bit budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response.Return.Anchored.Plan
open Sharp (eps)
open Cyclic.Orders.Joint.Scale (remaining AffineAt)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B H u v N K t b : ℕ}
namespace Sequence

def price (A : Sequence H u) (e : ℕ) :=
  A.third.output + A.cut + A.bits +
  (A.first.scale + A.second.scale + A.third.scale) +
  (A.first.width (e+A.bits) + A.second.width (e+A.bits) + A.third.width (e+A.bits))

lemma linear (B u v e : ℕ) (hH : 1 ≤ H) :
    affordable H ((sequence B u v H hH).price (e*H)) ((sequence B u v 1 le_rfl).price e) := by
  let A := sequence B u v H hH
  let D := sequence B u v 1 le_rfl
  have h₁ : Under A.first D.first := stage_under B u v hH
  have h₂ : Under A.second D.second := stage_under B u (secondDensity B u v) hH
  have h₃ : Under A.third D.third := stage_under B u (thirdDensity B u v) hH
  have ho : affordable H A.third.output D.third.output := next_le B u (thirdDensity B u v) hH
  have hc : affordable H A.cut D.cut := (h₁.cut.plus h₂.cut).plus h₃.cut
  have hb : affordable H A.bits D.bits := (h₁.bits.plus h₂.bits).plus h₃.bits
  have hx : affordable H (e*H+A.bits) (e+D.bits) := affordable.plus (show affordable H (e*H) e from le_rfl) hb
  exact (((ho.plus hc).plus hb).plus ((h₁.scale.plus h₂.scale).plus h₃.scale)).plus
    (((h₁.width hx).plus (h₂.width hx)).plus (h₃.width hx))

end Sequence
#print axioms Sequence.linear
end Cyclic.Orders.Joint.Response.Return.Anchored.Plan
end
