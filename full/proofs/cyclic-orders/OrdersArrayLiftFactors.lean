import OrdersArrayLiftIntegerLaw

/-! The product of two sample monomials is the monomial
whose exponents add. The weight of an output commutator
leaves enough room for that entire exponent. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d) (m : ℕ)
open Nil (axis axis_self)
open Finsupp (degree)


def SignedAxes : Prop :=
  ∀ a b, (∀ s t, G.comm (axis a s) (axis b t) = 0) ∨
    ∃ c, (∀ s t, G.comm (axis a s) (axis b t) = axis c (s*t)) ∨
      (∀ s t, G.comm (axis a s) (axis b t) = axis c (-(s*t)))

lemma comm_weight {a b c : Fin d} (h : G.comm (axis a 1) (axis b 1) c ≠ 0) :
    G.w a + G.w b ≤ G.w c := by
  exact le_of_not_gt fun he => h (G.level_comm (G.axis_level a 1) (G.axis_level b 1) c he)

lemma combined_index (a b : Fin (dim G m)) (c : Fin d)
    (hc : G.w (letter G m a) + G.w (letter G m b) ≤ G.w c) :
    ∃ l, letter G m l = c ∧ powers G m l = powers G m a + powers G m b := by
  have hh : 1 + degree (powers G m a + powers G m b) ≤ G.w c := by
    rw [map_add]
    have ha : 1 + degree (powers G m a) ≤ G.w (letter G m a) := (order G m a).property
    have hb : 1 + degree (powers G m b) ≤ G.w (letter G m b) := (order G m b).property
    omega
  refine ⟨key G m ⟨(c,powers G m a+powers G m b),hh⟩,?_⟩
  simp [key,letter,powers]

lemma factor_mul {a b l : Fin (dim G m)} (h : powers G m l = powers G m a + powers G m b)
    (z : Sample m) : factor G m l z = factor G m a z * factor G m b z := by
  unfold factor
  rw [h]
  exact Finsupp.prod_add_index (fun i _ => pow_zero (z i))
    (fun i _ r s => pow_add (z i) r s)

theorem comm_value (h : Closed G m) (a b : Fin (dim G m)) (s t : ℝ) (z : Sample m) :
    value G m ((raw G m h).commAxis a b s t) z =
      G.comm (axis (letter G m a) (s*factor G m a z)) (axis (letter G m b) (t*factor G m b z)) := by
  change value G m (join G m (join G m (axis a s) (axis b t))
    (join G m (axis a (-s)) (axis b (-t)))) z = _
  simp only [value_join,value_axis,Model.comm,G.inv_prod,G.inv_axis,neg_mul]

#print axioms comm_weight
#print axioms combined_index
#print axioms factor_mul
#print axioms comm_value

end Cyclic.Orders.Joint.ArrayLift
end
