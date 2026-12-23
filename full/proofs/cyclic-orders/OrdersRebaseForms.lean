import OrdersRebaseCommon
import OrdersLayersExactFourForm

/-! Precompose the original forms in every slot. The
identity holds at every input, including the region where
the taper vanishes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Shear (PairGuard CubicForm QuadraticForm)
open Gowers
variable {I J : Type} {X : I → Vec r} {Y : I → Vec s} {w : I → ℂ}


def shiftCubic (R : Fin r → Vec b) (a : Vec r) (c : Vec b) (F : CubicForm r) :
    CubicForm (r+(b+1)) :=
  NearFour.Exact.Cubic.substitute F (recover R a c) (recover R a c) (recover R a c)

def shiftQuadratic (R : Fin r → Vec b) (a : Vec r) (c : Vec b) (H : QuadraticForm r) :
    QuadraticForm (r+(b+1)) :=
  LinearMap.mk₂ ℝ (fun x y => H (recover R a c x) (recover R a c y))
    (by intros; simp only [map_add,LinearMap.add_apply])
    (by intros; simp only [map_smul,LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

def signal (F : CubicForm r) (H : QuadraticForm s)
    (X : I → Vec r) (Y : I → Vec s) (w : I → ℂ) (i : I) :=
  w i * e (F (X i) (X i) (X i) + H (Y i) (Y i))

theorem shifted_signal (R : Fin r → Vec b) (S : Fin s → Vec b) (a : Vec r)
    (a' : Vec s) (c : Vec b) (F : CubicForm r) (H : QuadraticForm s)
    (X : I → Vec r) (Y : I → Vec s) (Z : I → Vec b) (θ : I → ℝ) (w : I → ℂ) :
    signal (shiftCubic R a c F) (shiftQuadratic S a' c H)
      (raised R a c X Z) (raised S a' c Y Z) (tapered θ w) =
      tapered θ (signal F H X Y w) := by
  funext i
  simp only [signal,raised,tapered,shiftCubic,shiftQuadratic,
    NearFour.Exact.Cubic.substitute,LinearMap.mk₂_apply,LinearMap.comp_apply,
    recover_augment,mul_assoc]

#print axioms shifted_signal

end Cyclic.Orders.Joint.Rebase
end
