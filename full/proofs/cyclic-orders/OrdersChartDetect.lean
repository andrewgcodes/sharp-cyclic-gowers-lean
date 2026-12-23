import OrdersChartMarkedPair
import OrdersPlaneSlant
import OrdersComparisonBox

/-! A frequent one-dimensional readout controls all entries in
the scaled difference, after a common multiplier. Representatives
are fixed before selecting the successful set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open NearFour.Metric (Close)
open Cube (pr)
open Cyclic.Orders.Joint.Scale (columns evaluate bundle)
open Rectify (Long Admissible)
variable [NeZero p] {Z : ZMod p → Vec r} {E G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {R L : ℝ} {D : ZMod p → Prop}
  {ref : Coeff r → ZMod p}

namespace Data
variable (A : Data n K C Z)

def read (ref : Coeff r → ZMod p) (s : ZMod p) : (Fin r → G) →+ G :=
  evaluate (A.fine s-A.fine (ref (A.coarse s)))

def trimVec (g : Fin r → G) := A.pack (Gradient.model g)

lemma trimVec_eval (g : Fin r → G) (x : ZMod p) :
    evaluate (A.fine x) (A.trimVec g) = evaluate (A.fine x) g := A.pack_apply (Gradient.model g) x

lemma read_trim (ref : Coeff r → ZMod p) (s : ZMod p) (g : Fin r → G) :
    A.read ref s (A.trimVec g) = A.read ref s g := by
  rw [read,Joint.Scale.evaluate_sub,Joint.Scale.evaluate_sub,A.trimVec_eval,A.trimVec_eval]

lemma observed (ref : Coeff r → ZMod p) (g : Fin r → G)
    (x y : ZMod p) (he : A.coarse x = A.coarse y) :
    Gradient.model g (A.fine x)-Gradient.model g (A.fine y) =
      A.read ref x g - A.read ref y g := by
  rw [read,read,Joint.Scale.evaluate_sub,Joint.Scale.evaluate_sub,he,
    sub_sub_sub_cancel_right]
  rfl

end Data
end Cyclic.Orders.Joint.Chart
end
