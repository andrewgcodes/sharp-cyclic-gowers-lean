import OrdersArrayLiftSupport

/-! In the coefficient chart the filtration is the
coordinate filtration for the remaining weights. In
particular there are no constraints among the high
coordinates of a level. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)


variable (G : Model d)

def level (i : ℕ) (X : sampleGroup G m) : Prop :=
  Filtered G.w i (fun y => G.ofVec.symm (observe G y X))

lemma level_iff (X : sampleGroup G m) :
    level G i X ↔ ∀ a (t : Exponent m), G.w a < i + degree t →
      coeff t (coordinate G X a) = 0 := by
  unfold level Filtered
  have he (a : Fin d) : (fun y => G.ofVec.symm (observe G y X) a) =
      (fun y => eval y (coordinate G X a)) :=
    funext fun y => (coordinate_value G X a y).symm
  simp only [he,depth_iff]

theorem level_chart (X : sampleGroup G m) :
    level G i X ↔ ∀ u, weight u < i → extract G X u = 0 := by
  rw [level_iff]
  constructor
  · intro h u hu
    unfold weight at hu
    exact h _ _ (by omega)
  intro h a t ht
  by_cases h₁ : 1 + degree t ≤ G.w a
  · let u : Coeff G.w m 1 := ⟨(a,t),h₁⟩
    have hu : weight u < i := by
      change G.w a - degree t < i
      omega
    exact h u hu
  exact outside G X a t h₁

theorem level_realize (c : Coordinates G.w m) :
    level G i (realize G c) ↔ ∀ u, weight u < i → c u = 0 := by
  rw [level_chart,extract_realize]

#print axioms level_iff
#print axioms level_chart
#print axioms level_realize

end Cyclic.Orders.Joint.ArrayLift
end
