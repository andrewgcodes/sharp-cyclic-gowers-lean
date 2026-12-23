import OrdersThreeCommutator

/-! The same coefficient gives the presentation
height and the iterated derivative at zero. Both bounds
are one, including for a product with no factors. -/
noncomputable section
namespace Cyclic.Orders.Joint.Three
open Nil (Model Vec axis integral)
open Nil.Balance
open U3
open scoped Classical ComplexConjugate NNReal BigOperators
set_option autoImplicit false
variable {d s : ℕ}


lemma derivative_scalar (c : ℝ) : deriv (fun t : ℝ => c*t) 0 = c := by
  simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul c).deriv

theorem current_presentation (d : ℕ) : (current d).PresentationHeight 1 := by
  intro i j k
  obtain ⟨c,hc,h⟩ := axis_comm i j k
  rw [h]
  rcases hc with rfl|rfl|rfl <;> norm_num

theorem current_rational (d : ℕ) : (current d).Rationality 1 := by
  intro i j k
  obtain ⟨c,hc,h⟩ := axis_comm i j k
  have he : (current d).bracket i j k = c := by
    simp only [Nil.Model.bracket,h,derivative_scalar]
  rw [he]
  rcases hc with rfl|rfl|rfl
  · exact ⟨0,by norm_num,by decide,by decide⟩
  · exact ⟨1,by norm_num,by decide,by decide⟩
  · exact ⟨-1,by norm_num,by decide,by decide⟩

theorem current_realized (d : ℕ) : (current d).Realized :=
  (current d).realized (current_rational d) (current_presentation d)

#print axioms derivative_scalar
#print axioms current_presentation
#print axioms current_rational
#print axioms current_realized

end Cyclic.Orders.Joint.Three
end
