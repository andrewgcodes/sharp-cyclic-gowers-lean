import OrdersArrayLiftJoin
import OrdersShortRaw

/-! The coefficient group now fits the ordered chart
construction as soon as its integer coefficients are known
to form a lattice. State this last property explicitly. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {l : ℕ}
variable (G : Model d) (m : ℕ)


def Closed : Prop :=
  ∀ {x y : Vec (dim G m)}, Nil.integral x → Nil.integral y → Nil.integral (join G m x y)

def raw (h : Closed G m) : Nil.Raw (dim G m) where
  step := G.step
  w := grade G m
  positive := grade_pos G m
  degree := grade_bound G m
  sorted := grade_sorted G m
  mul := join G m
  assoc := join_assoc G m
  axis_add := join_axis G m
  law := join_law G m
  mul_integral := h

def projectAt (h : Closed G m) (z : Sample m) (x : Vec (dim G m)) :=
  value G m ((raw G m h).encode x) z

theorem project_mul (h : Closed G m) (z : Sample m) (x y : Vec (dim G m)) :
    projectAt G m h z ((raw G m h).model.mul x y) =
      G.mul (projectAt G m h z x) (projectAt G m h z y) := by
  unfold projectAt
  rw [Nil.Raw.encode_mul]
  exact value_join G m _ _ z

theorem project_axis (h : Closed G m) (z : Sample m) (a : Fin (dim G m)) (t : ℝ) :
    projectAt G m h z (Nil.axis a t) = Nil.axis (letter G m a) (t*factor G m a z) := by
  unfold projectAt
  rw [Nil.Raw.encode_axis]
  exact value_axis G m a t z

#print axioms raw
#print axioms project_mul
#print axioms project_axis

end Cyclic.Orders.Joint.ArrayLift
end
