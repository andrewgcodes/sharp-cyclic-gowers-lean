import OrdersThreeModel

/-! Read the commutator in one Heisenberg
factor at a time. Only the central coordinate survives,
and the coefficient on axes is zero or a unit. -/
noncomputable section
namespace Cyclic.Orders.Joint.Three
open Nil (Model Vec axis integral)
open Nil.Balance
open U3
open scoped Classical ComplexConjugate NNReal BigOperators
set_option autoImplicit false
variable {d s : ℕ}


lemma comm_s (x y : Vec (3*d)) (k : Fin d) :
    (current d).comm x y (H.key 0 k) = 0 := by
  change (H.read ((current d).comm x y)).s k = 0
  rw [read_comm]
  simp only [H.mul_s,H.inv_s,Pi.add_apply,Pi.neg_apply]
  ring

lemma comm_t (x y : Vec (3*d)) (k : Fin d) :
    (current d).comm x y (H.key 1 k) = 0 := by
  change (H.read ((current d).comm x y)).t k = 0
  rw [read_comm]
  simp only [H.mul_t,H.inv_t,Pi.add_apply,Pi.neg_apply]
  ring

lemma comm_z (x y : Vec (3*d)) (k : Fin d) :
    (current d).comm x y (H.key 2 k) =
      x (H.key 1 k) * y (H.key 0 k) - y (H.key 1 k) * x (H.key 0 k) := by
  change (H.read ((current d).comm x y)).z k =
    (H.read x).t k * (H.read y).s k - (H.read y).t k * (H.read x).s k
  rw [read_comm]
  simp only [H.mul_z,H.inv_z,H.mul_s,H.mul_t,H.inv_s,Pi.add_apply,Pi.neg_apply,Pi.mul_apply]
  ring

theorem axis_comm (i j : Fin (3*d)) : ∀ k : Fin (3*d),
    ∃ c : ℝ, (c = 0 ∨ c = 1 ∨ c = -1) ∧
      ∀ r u : ℝ, (current d).comm (axis i r) (axis j u) k = c*r*u := by
  refine H.keys ?_
  intro a k
  fin_cases a
  · refine ⟨0,.inl rfl,?_⟩
    intro r u
    rw [zero_mul,zero_mul]
    exact comm_s (axis i r) (axis j u) k
  · refine ⟨0,.inl rfl,?_⟩
    intro r u
    rw [zero_mul,zero_mul]
    exact comm_t (axis i r) (axis j u) k
  let c : ℝ := (if H.key 1 k = i then 1 else 0)*(if H.key 0 k = j then 1 else 0) -
    (if H.key 1 k = j then 1 else 0)*(if H.key 0 k = i then 1 else 0)
  refine ⟨c,?_,?_⟩
  · unfold c
    split_ifs <;> norm_num
  intro r u
  change (current d).comm (axis i r) (axis j u) (H.key 2 k) = c*r*u
  rw [comm_z]
  unfold Coord.axis c
  split_ifs <;> ring

#print axioms comm_s
#print axioms comm_t
#print axioms comm_z
#print axioms axis_comm

end Cyclic.Orders.Joint.Three
end
