import OrdersDenomLower
import OrdersBalanceDefs
import SharpPartnersPhase

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset Balance Filter Topology
open Sharp.Obstruction (rounded)
open Sharp.Vertical (realZ)
open scoped Classical BigOperators
set_option autoImplicit false

variable {m r p : ℕ}

def phase (m r : ℕ) (x : Vec (dim m r)) : ℂ :=
  Gowers.e (eval (read m r x).c (-(realZ (rounded (time m r x)))))

def signal {p : ℕ} [NeZero p] (m r : ℕ) (u : Cycle (model m r) p) :=
  fun x => phase m r (u.rep x)

def Pure (m r : ℕ) (F : (model m r).Readout) : Prop :=
  ∀ c x, F ((model m r).leftAction (center m r c) x) = Gowers.e c * F x

theorem phase_norm (m r : ℕ) (x : Vec (dim m r)) : ‖phase m r x‖ = 1 :=
  Sharp.Twist.phase_norm _

end Cyclic.Orders.Nil.Lower
end
