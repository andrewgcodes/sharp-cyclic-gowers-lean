import OrdersTensorStack

/-! Evaluate the full bilinear part by a real
linear map on the product list, using the same row for the
real and residue coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)


def Sheet.coarseSlot (x : ZMod p) := collect 0 (S.C (S.X x))

def Sheet.mixedInput (x : Point (ZMod p)) : Vec S.width :=
  S.stack
    (fun i j => S.coarseSlot (entry i x) j • (S.old i).H (companion i x))
    (fun i j => S.X (entry i x) j • (S.slope i).lower.H (companion i x))

def Sheet.crossRow (i : Fin 3) : Vec S.width →ₗ[ℝ] Y S.q :=
  ∑ j, ((S.slope i).crossPart (axis j)).comp (S.nextRow i j)

def Sheet.cross : Vec S.width →ₗ[ℝ] Y S.q := ∑ i, S.crossRow i

def Sheet.pure (x : Point (ZMod p)) : Y S.q :=
  ∑ i, (S.slope i).ordinary S.X i x

lemma Sheet.row_eval (i : Fin 3) (x : Point (ZMod p)) :
    S.crossRow i (S.mixedInput x) = (S.slope i).coupled S.X i x := by
  simp only [Sheet.crossRow,Sheet.mixedInput,LinearMap.sum_apply,LinearMap.comp_apply,
    Sheet.next_stack,map_smul,SlopeRow.coupled]
  conv_rhs => rw [← NearFour.Exact.Pivot.expansion (S.X (entry i x)),map_sum,LinearMap.sum_apply]
  exact sum_congr rfl fun j _ => by rw [map_smul,LinearMap.smul_apply]

lemma Sheet.response_eval (x : Point (ZMod p)) :
    S.response x = S.pure x + S.cross (S.mixedInput x) := by
  simp only [Sheet.response,Sheet.pure,Sheet.cross,LinearMap.sum_apply,
    Sheet.row_eval,sum_add_distrib]

lemma Sheet.initial_eval (x : Point (ZMod p)) :
    S.oldMap (S.prev (S.mixedInput x)) = S.initial x := by
  rw [Sheet.mixedInput,Sheet.prev_stack]
  rfl

#print axioms Sheet.row_eval
#print axioms Sheet.response_eval
#print axioms Sheet.initial_eval

end Cyclic.Orders.Joint.Response
end
