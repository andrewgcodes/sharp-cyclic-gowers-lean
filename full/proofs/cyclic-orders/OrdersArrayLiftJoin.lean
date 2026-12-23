import OrdersArrayLiftSubstitute

/-! The coefficient of each monomial in the product
has precisely the available weighted degree. Extract the
mixed correction after the two identity laws. -/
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


set_option maxHeartbeats 1000000 in
lemma join_component (a : Fin d) :
    PolyWord (grade G m) (G.w a) (fun x y => component G m (join G m x y) a) := by
  obtain ⟨R,hr,he⟩ := cross_substitute (G.law a)
    (P:=fun b x _ => component G m x b) (Q:=fun b _ y => component G m y b)
    (u:=grade G m) (left_input (m:=m) G) (right_input (m:=m) G)
  have hh : (fun x y => component G m (join G m x y) a) =
      (fun x y => R x y + (component G m x a + component G m y a)) := by
    funext x y
    apply MvPolynomial.funext
    intro z
    simp only [map_add,he,component_eval,value_join,sub_add_cancel]
  rw [hh]
  exact hr.add ((left_input G a).add (right_input G a))

theorem join_word (a : Fin (dim G m)) :
    Cyclic.Sharp.Balance.Word (grade G m) (grade G m a) (fun x y => join G m x y a) := by
  have h := (join_component G m (letter G m a) (powers G m a)).2
  simp only [component_at] at h
  exact h

theorem join_law (a : Fin (dim G m)) :
    Cross (grade G m) (grade G m a) (fun x y => join G m x y a - (x a + y a)) := by
  simpa only [join_zero,zero_join,Pi.zero_apply,add_zero] using (join_word G m a).mixed

#print axioms join_component
#print axioms join_word
#print axioms join_law

end Cyclic.Orders.Joint.ArrayLift
end
