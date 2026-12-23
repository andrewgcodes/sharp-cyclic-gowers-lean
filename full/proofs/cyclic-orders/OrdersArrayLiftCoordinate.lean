import OrdersArrayLiftSubgroup
import Mathlib.Algebra.MvPolynomial.Funext

/-! Each real-valued coordinate has a unique polynomial
representative. This provides a coefficient chart without
choosing a representation separately at each sample. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d)


def coordinate (X : sampleGroup G m) (a : Fin d) : MvPolynomial (Fin m) ℝ :=
  Classical.choose ((show Family G.w (fun z => G.ofVec.symm (X.val z)) from X.property) a)

lemma coordinate_degree (X : sampleGroup G m) (a : Fin d) :
    (coordinate G X a).totalDegree ≤ G.w a - 1 := by
  have h : Family G.w (fun z => G.ofVec.symm (X.val z)) := X.property
  exact (Classical.choose_spec (h a)).1

lemma coordinate_value (X : sampleGroup G m) (a : Fin d) (y : Sample m) :
    eval y (coordinate G X a) = G.ofVec.symm (observe G y X) a := by
  have h : Family G.w (fun z => G.ofVec.symm (X.val z)) := X.property
  exact (Classical.choose_spec (h a)).2 y

theorem coordinate_unique (X : sampleGroup G m) (a : Fin d)
    (P : MvPolynomial (Fin m) ℝ) (h : ∀ y, eval y P = G.ofVec.symm (observe G y X) a) :
    coordinate G X a = P :=
  MvPolynomial.funext fun y => (coordinate_value G X a y).trans (h y).symm

theorem coordinate_injective :
    Function.Injective (coordinate G (m:=m)) := by
  intro X Y he
  apply observe_ext G
  intro y
  apply G.ofVec.symm.injective
  funext i
  rw [← coordinate_value,← coordinate_value,he]

#print axioms coordinate_degree
#print axioms coordinate_value
#print axioms coordinate_unique
#print axioms coordinate_injective

end Cyclic.Orders.Joint.ArrayLift
end
