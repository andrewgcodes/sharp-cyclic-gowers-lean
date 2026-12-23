import OrdersArrayLiftTwistedFamily

/-! Return the ordered coordinates of any admissible
sample family. Evaluation at every real site characterizes
them and ordinary integral coefficients imply lattice membership. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}


def inCoordinates (h : Closed G m) (hx : Family G.w X) : Vec (dim G m) :=
  (raw G m h).decode (pack G m ⟨fun z => G.ofVec (X z),hx⟩)

theorem project_inCoordinates (h : Closed G m) (hx : Family G.w X) (z : Sample m) :
    projectAt G m h z (inCoordinates h hx) = X z := by
  unfold projectAt inCoordinates
  rw [Nil.Raw.encode_decode,value,Equiv.symm_apply_apply]
  exact G.ofVec.symm_apply_apply _

theorem project_ext (h : Closed G m) {x y : Vec (dim G m)}
    (he : ∀ z, projectAt G m h z x = projectAt G m h z y) : x = y := by
  have ht : (raw G m h).encode x = (raw G m h).encode y := value_ext G m he
  exact (Function.LeftInverse.injective (raw G m h).decode_encode) ht

theorem inCoordinates_integral (h : Closed G m) (hx : Family G.w X)
    (hX : IntegerFamily X) : Nil.integral (inCoordinates h hx) := by
  apply ((raw G m h).encode_integral_iff _).mp
  intro i
  obtain ⟨P,hP,he⟩ := hX (letter G m i)
  have hr : component G m ((raw G m h).encode (inCoordinates h hx)) (letter G m i) = P := by
    apply MvPolynomial.funext
    intro z
    rw [component_eval,he]
    exact congrFun (project_inCoordinates h hx z) _
  rw [← component_at G m ((raw G m h).encode (inCoordinates h hx)) i,hr]
  exact hP _

#print axioms project_inCoordinates
#print axioms project_ext
#print axioms inCoordinates_integral

end Cyclic.Orders.Joint.ArrayLift
end
