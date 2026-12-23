import OrdersEdgeRate

/-! Relabel a triple by placing the variable input first.
The ordered pair of companions determines the line. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Return.Anchored.Plan.Packet (point)
open scoped Classical BigOperators
set_option autoImplicit false
namespace TripleSlope
variable {p d n m v a b c : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
  {π : E →+ G} {x u : ZMod p → Coeff d} {D : Point (ZMod p) → Prop}
  {f : Point (ZMod p) → G}




def turn (i : Fin 3) : Point (ZMod p) ≃ Point (ZMod p) where
  toFun z := point i z.2.1 z.2.2 z.1
  invFun z := ![z,(z.2.1,z.1,z.2.2),(z.2.2,z.1,z.2.1)] i
  left_inv := by intro z;fin_cases i <;> rfl
  right_inv := by intro z;fin_cases i <;> rfl

def companion (i : Fin 3) (z : Point (ZMod p)) := ((turn i).symm z).2
def entry (i : Fin 3) (z : Point (ZMod p)) := ((turn i).symm z).1

theorem again (i : Fin 3) (z : Point (ZMod p)) :
    point i (companion i z).1 (companion i z).2 (entry i z) = z :=
  (turn i).apply_symm_apply z

theorem on_line (i : Fin 3) (v : ZMod p × ZMod p) (t : ZMod p) :
    companion i (point i v.1 v.2 t) = v ∧ entry i (point i v.1 v.2 t) = t := by
  change ((turn i).symm (turn i (t,v))).2 = v ∧ ((turn i).symm (turn i (t,v))).1 = t
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

#print axioms again
end TripleSlope
end Cyclic.Orders.Joint.Response
end
