import OrdersMetricReturnUse
import OrdersMeetChainFifth

/-! The variable density exponent in the original
dictionary estimate is bounded by a fixed multiple of the
input bit scale. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Probe (Net allRelations tolerance allCorners)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost total bits)

open Cyclic.Orders.Joint.Response.Scale (room horizon)
open Gowers
open Gowers.Glue (unit)
open Return.Anchored (Plan)
open Return.Anchored.Plan (top)


lemma pair_density (C s t b v : ℕ) (ht : 1 ≤ t) :
    C*(s*t^b)+s*t^b+(8*(v*t^b)+3) ≤ (C*s+s+8*v+3)*t^b := by
  have hh : 1 ≤ t^b := one_le_pow₀ ht
  rw [add_mul,add_mul,add_mul,mul_assoc C,mul_assoc 8]
  omega

#print axioms pair_density

end Cyclic.Orders.Joint.Response
end
