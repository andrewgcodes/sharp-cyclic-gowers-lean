import OrdersNearDefs

noncomputable section
namespace Cyclic.Orders.Near
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d : ℕ} {Ω H : Type} [Fintype Ω] [Fintype H]
variable {ν : Law Ω} {X : Word d → Ω → H} {Z : Word d → H → ℝ}

def tail (ν : Law Ω) (X : Word d → Ω → H) (Z : Word d → H → ℝ) (u : ℝ) :=
  ν.probability (fun x => ∃ w, u < |Z w (X w x)|)

end Cyclic.Orders.Near
end
