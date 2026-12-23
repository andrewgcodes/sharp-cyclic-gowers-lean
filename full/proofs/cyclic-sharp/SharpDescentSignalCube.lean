import SharpDescentPhaseCube
import SharpCoordTime
import SharpBalanceMenu
import SharpShortWindowDefs

/-! The same signal works for all requested competitor bounds. Its
fourth cube product is exactly one whenever the centered clock of each
vertex lies in the open quarter window. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance
set_option autoImplicit false
variable {p r : ℕ} [NeZero p]

lemma signal_norm (u : Cycle (model r) p) (x : ZMod p) : ‖signal r u x‖ = 1 :=
  phase_norm r _

theorem signal_cube (u : Cycle (model r) p) (h : Fin 4 → ZMod p) (x : ZMod p)
    (hc : ∀ w : Vertex 4, ∀ i : Fin r,
      |centered (((Gowers.vertex h x w).val:ℝ) • time r (u.path 1)) i| < 1/4) :
    Gowers.cube (fun _ : Vertex 4 => signal r u) h x = 1 := by
  apply phase_cube_mod (x := fun w => u.rep (Gowers.vertex h x w)) (u.polynomial 4 x h)
  intro w i
  rw [time_rep]
  exact hc w i

theorem signal_lower_of_window (hw : WindowStatement) (hp : Odd p) (u : Cycle (model r) p) :
    (1/4:ℝ)^r ≤ Gowers.U 4 (signal r u) :=
  hw hp _ (time_integral u) _ (signal_cube u)

#print axioms signal_norm
#print axioms signal_cube
#print axioms signal_lower_of_window

end Cyclic.Sharp.Obstruction
