import OrdersApexTransfer
import OrdersUnits

/-! The periodic lift and both height bounds are discharged here.
The only remaining input is a finite menu of prime tests with a
sharp bound on the number of blocks. -/
noncomputable section
namespace Cyclic.Orders.Nil.Transfer
set_option autoImplicit false
variable {s : ℕ}

theorem pull_blocks (hs : 2 ≤ s) : PullBlocks s := by
  intro T D hstep hb hf
  exact Units.pull (T := T) hs hstep hb hf

theorem sharp_transfer (hs : 2 ≤ s) (h : BlocksPrime s) : Goal.ExactUpper s :=
  exact_upper_of_blocks hs (pull_blocks hs) h

#print axioms pull_blocks
#print axioms sharp_transfer
end Cyclic.Orders.Nil.Transfer
end
