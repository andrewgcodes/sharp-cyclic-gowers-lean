import OrdersArrayLiftProduct
import OrdersCoordGeometry

/-! The sample maps form a subgroup with pointwise
operations. Evaluation at each sample is a homomorphism
with a common section given by constant maps. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d)


def sampleGroup (m : ℕ) : Subgroup (Sample m → G.Point) where
  carrier := {X | Family G.w (fun z => G.ofVec.symm (X z))}
  one_mem' := family_zero G.w
  mul_mem' {X Y} hx hy :=
    family_mul G (X:=fun z => G.ofVec.symm (X z)) (Y:=fun z => G.ofVec.symm (Y z)) hx hy
  inv_mem' {X} hx := family_inv G (X:=fun z => G.ofVec.symm (X z)) hx

def observe (y : Sample m) : sampleGroup G m →* G.Point where
  toFun X := X.val y
  map_one' := rfl
  map_mul' _ _ := rfl

def embed (m : ℕ) : G.Point →* sampleGroup G m where
  toFun x := ⟨fun _ => x,fun i => constant (G.ofVec.symm x i) (G.w i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma observe_embed (y : Sample m) (x : G.Point) : observe G y (embed G m x) = x := rfl

lemma observe_onto (y : Sample m) : Function.Surjective (observe G y) :=
  fun x => ⟨embed G m x,rfl⟩

lemma observe_ext {X Y : sampleGroup G m} (h : ∀ y, observe G y X = observe G y Y) :
    X = Y :=
  Subtype.ext (funext h)

#print axioms observe_embed
#print axioms observe_onto
#print axioms observe_ext

end Cyclic.Orders.Joint.ArrayLift
end
