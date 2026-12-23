import OrdersPolarFaces

/-! A moving affine coefficient contributes the
three opposite second differences. The full third difference
of the multiplier is kept even for an unrestricted integer
word. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}


def affineSlot (u : ℝ) (v : Fin 3 → ℝ) (w : Word 3) := u + ∑ j ∈ w, v j

set_option maxHeartbeats 1200000 in
lemma moving (u : ℝ) (v : Fin 3 → ℝ) (g : Word 3 → ℝ) :
    alternating (fun w => affineSlot u v w * g w) =
      -(u * third g) - v 0 * (rect g ∅ 1 2 + third g) -
      v 1 * (rect g ∅ 0 2 + third g) - v 2 * (rect g ∅ 0 1 + third g) := by
  rw [alternating_eq]
  simp only [third,rect,affineSlot,
    show (insert 1 (∅:Word 3)) = {1} from rfl,
    show (insert 2 (∅:Word 3)) = {2} from rfl,
    show (insert 0 (∅:Word 3)) = {0} from rfl,
    sum_insert (by decide : (0:Fin 3) ∉ ({1,2}:Word 3)),
    sum_insert (by decide : (0:Fin 3) ∉ ({1}:Word 3)),
    sum_insert (by decide : (0:Fin 3) ∉ ({2}:Word 3)),
    sum_insert (by decide : (1:Fin 3) ∉ ({2}:Word 3)),sum_empty,sum_singleton]
  ring

lemma moving_clean (u : ℝ) (v : Fin 3 → ℝ) (g : Word 3 → ℝ) (h : third g = 0) :
    alternating (fun w => affineSlot u v w * g w) =
      -(v 0 * rect g ∅ 1 2 + v 1 * rect g ∅ 0 2 + v 2 * rect g ∅ 0 1) := by
  rw [moving,h]
  ring

#print axioms moving
#print axioms moving_clean

end Cyclic.Orders.Joint.Polarize
end
