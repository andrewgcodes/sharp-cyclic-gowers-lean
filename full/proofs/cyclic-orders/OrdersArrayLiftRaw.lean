import OrdersArrayLiftOrder

/-! Transport the pointwise group operation to the
sorted vector of ordinary coefficients. Evaluation commutes
with this operation at every real sample. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d) (m : ℕ)


def pack : sampleGroup G m ≃ Vec (dim G m) where
  toFun X a := extract G X (order G m a)
  invFun x := realize G (fun u => x (key G m u))
  left_inv X := by
    apply extract_injective G
    rw [extract_realize]
    funext u
    simp only [key,Equiv.apply_symm_apply]
  right_inv x := by
    funext i
    simp only [extract_realize,key,Equiv.symm_apply_apply]

def join (x y : Vec (dim G m)) := pack G m ((pack G m).symm x * (pack G m).symm y)

def value (x : Vec (dim G m)) (z : Sample m) :=
  G.ofVec.symm (observe G z ((pack G m).symm x))

lemma unpack_join (x y : Vec (dim G m)) :
    (pack G m).symm (join G m x y) = (pack G m).symm x * (pack G m).symm y :=
  Equiv.symm_apply_apply _ _

lemma join_assoc (x y z : Vec (dim G m)) :
    join G m (join G m x y) z = join G m x (join G m y z) := by
  apply (pack G m).symm.injective
  simp only [unpack_join,mul_assoc]

lemma value_join (x y : Vec (dim G m)) (z : Sample m) :
    value G m (join G m x y) z = G.mul (value G m x z) (value G m y z) := by
  unfold value
  rw [unpack_join,map_mul]
  rfl

theorem value_ext {x y : Vec (dim G m)} (h : ∀ z, value G m x z = value G m y z) :
    x = y := by
  apply (pack G m).symm.injective
  exact observe_ext G fun z => G.ofVec.symm.injective (h z)

#print axioms unpack_join
#print axioms join_assoc
#print axioms value_join
#print axioms value_ext

end Cyclic.Orders.Joint.ArrayLift
end
