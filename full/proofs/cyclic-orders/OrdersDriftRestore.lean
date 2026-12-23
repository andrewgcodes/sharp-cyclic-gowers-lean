import OrdersDriftQuotient
import OrdersMenuColumns

/-! On the original real subgroup short connected errors have
literal integer presentations in the original box. -/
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

lemma box_close {x : ℝ} (hx : IBox n U x) (W : Submodule ℝ (Vec r)) :
    Close (step U W) (2^n) (real U W x) :=
  (close_iff (x,0)).mpr (NearFour.Slope.Small.of_box W hx)

theorem restore {x : ℝ} (hg : Gap U W R)
    (hx : Close (step U W) D (real U W x)) (h : D+r*R ≤ 2^n) :
    IBox n U x := by
  obtain ⟨e,he,hr,hi⟩ := ((close_iff (x,0)).mp hx).represent hg
  change Coord.integral (e-0) at hi
  rw [sub_zero] at hi
  obtain ⟨z,hz,hz'⟩ := Menu.int_vector (x:=e) (n:=n) hi
    (fun i => (show |e i| ≤ ‖e‖ from norm_le_pi_norm e i).trans (he.trans h))
  refine ⟨z,hz,?_⟩
  change read U e = x at hr
  rw [← hr]
  change (∑ i, U i * e i) = _
  simp only [Denom.Exact.ev,zsmul_eq_mul,hz',mul_comm]

theorem exists_gap (U : Vec r) (R : ℝ) (hR : 0 ≤ R) :
    ∃ W, Gap U W R := NearFour.Slope.gap U hR

#print axioms box_close
#print axioms restore
end Cyclic.Orders.Joint.Drift
end
