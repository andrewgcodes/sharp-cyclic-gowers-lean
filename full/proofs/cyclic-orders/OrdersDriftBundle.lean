import OrdersClockBox
import OrdersDriftCommon

/-! Connecting the real error relation, its correction, and its
short integer readout. The gap, which may be chosen after the
word bounds, is common to all the clocks. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}

theorem quotient (U : Vec r) (hR : 0 ≤ R) :
    ∃ W : Submodule ℝ (Vec r), Gap U W R ∧ Function.Injective (real U W) ∧
      (∀ n x, IBox n U x → Close (step U W) (2^n) (real U W x)) ∧
      (∀ {D : ℝ} {x : ℝ} {n : ℕ}, Close (step U W) D (real U W x) →
        D+r*R ≤ 2^n → IBox n U x) := by
  obtain ⟨W,hW⟩ := exists_gap U R hR
  exact ⟨W,hW,real_injective ..,fun _ _ h => box_close h W,fun h h' => restore hW h h'⟩

#print axioms quotient
end Cyclic.Orders.Joint.Drift
end
