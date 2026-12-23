import OrdersHistoricalZero

/-! Both directions use one measured alphabet. Transposing a
chart retains its hidden entries, columns, and coordinate count. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec BiAffine)
open Response (Form)
variable {p r s d n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def swapForm (P : Form r s V) : Form s r V := ⟨P.const,P.right,P.left,P.bil.flip⟩

def swapScalar (P : BiAffine r s) : BiAffine s r := ⟨P.const,P.right,P.left,P.bil.flip⟩

lemma swapped (P : Form r s V) (x : Vec r) (y : Vec s) :
    (swapForm P).eval y x = P.eval x y := by
  simp only [swapForm,Form.eval,LinearMap.flip_apply]
  abel

lemma swapped_scalar (P : BiAffine r s) (x : Vec r) (y : Vec s) :
    (swapScalar P).eval y x = P.eval x y := by
  simp only [swapScalar,BiAffine.eval,LinearMap.flip_apply]
  ring

namespace Plane

variable {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

def transpose (M : Plane p r s d n A q) :
    Plane p s r d n (A ∘ Prod.swap) (Function.swap q) where
  Z := M.Y
  Y := M.Z
  U := M.U
  P := swapForm M.P
  Q := swapScalar ∘ M.Q
  E := Function.swap M.E
  hz := M.hy
  hy := M.hz
  bounded := fun x y h => M.bounded y x h
  residue := fun x y h i => by
    rw [Function.comp_apply,swapped_scalar]
    exact M.residue y x h i
  value := fun x y h => by
    rw [swapped]
    exact M.value y x h

lemma same_alphabet (M : Plane p r s d n A q) (k : ℕ) :
    alphabet k M.transpose.U = alphabet k M.U := rfl

#print axioms same_alphabet
end Plane
end Cyclic.Orders.Joint.Menu
end
