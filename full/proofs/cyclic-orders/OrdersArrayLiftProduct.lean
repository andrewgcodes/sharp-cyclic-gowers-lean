import OrdersArrayLiftDegree
import OrdersModelPoly

/-! The graded substitution laws for the original model
preserve the sample degree bound under both multiplication
and inversion. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial


def Family (w : Fin d → ℕ) (X : Sample m → Vec d) :=
  ∀ a, Bounded (w a) (fun z => X z a)

variable {X Y : Sample m → Vec d}

def sampleGrading (m : ℕ) : Nil.Grading (Sample m) where
  deg := Bounded
  const := fun c => constant c _
  mono := fun h hf => Bounded.mono hf h
  add := fun hf hg => Bounded.add hf hg
  mul := fun hf hg => Bounded.mul hf hg

lemma family_zero (w : Fin d → ℕ) : Family (m:=m) w (fun _ => 0) :=
  fun _ => constant 0 _

theorem family_mul (G : Model d) (hx : Family G.w X) (hy : Family G.w Y) :
    Family G.w (fun z => G.mul (X z) (Y z)) :=
  Nil.PolynomialOps.prod (sampleGrading m) (G:=G) (p:=X) (q:=Y) hx hy

theorem family_inv (G : Model d) (hx : Family G.w X) :
    Family G.w (fun z => G.inv (X z)) :=
  Nil.PolynomialOps.inv (sampleGrading m) (G:=G) (p:=X) hx

#print axioms family_zero
#print axioms family_mul
#print axioms family_inv

end Cyclic.Orders.Joint.ArrayLift
end
