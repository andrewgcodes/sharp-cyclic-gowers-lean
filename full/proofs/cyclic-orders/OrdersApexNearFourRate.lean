import OrdersApexNearFour
import OrdersControlNearFourPattern

/-! The cubic matrix count remains quadratic after the common-clock
construction. The number of sites enters only the marked dimensions. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped Classical
set_option autoImplicit false
variable {A b R r s m t : ℕ} [NeZero m]

theorem shear_size (hR : 1 ≤ R) (hr : r ≤ R) (hs : s ≤ R) (hm : m ≤ R) :
    16*(Fintype.card (Letter r s) + (shear r s).dim m) ≤ 720*R^2 := by
  have h : r+s+1 ≤ 3*R := by omega
  have hn : Fintype.card (Letter r s) ≤ 5*R^2 := by
    rw [Letter.card]
    nlinarith [Nat.mul_le_mul hr hr]
  have hd : (shear r s).dim m ≤ 39*R^2 := by
    refine (shear_dim r s m).trans ?_
    have hsq := Nat.pow_le_pow_left h 2
    have hp := Nat.mul_le_mul hm h
    nlinarith only [hsq,hp]
  omega

theorem shear_rate (hA : 1 ≤ A) (ht : 2 ≤ t)
    (hr : r ≤ A*t^(b+1)) (hs : s ≤ A*t^(b+1)) (hm : m ≤ A*t^(b+1)) :
    16*(Fintype.card (Letter r s) + (shear r s).dim m) ≤ 720*A^2*t^(2*(b+1)) := by
  refine (shear_size (Nat.mul_pos hA (by positivity)) hr hs hm).trans_eq ?_
  rw [mul_pow,← pow_mul,Nat.mul_comm (b+1) 2,Nat.mul_assoc 720]

theorem shear_clock (hA : 1 ≤ A) (ht : 2 ≤ t)
    (hr : r ≤ A*t^(b+1)) (hs : s ≤ A*t^(b+1)) (hm : m ≤ A*t^(b+1)) :
    let P := Clock.raised (shear r s)
    P.dim m ≤ 720*A^2*t^(2*(b+1)) ∧ (P.model m).step = 3 ∧ (P.model m).Realized ∧
      (P.model m).Rationality 1 ∧ (P.model m).PresentationHeight 1 := by
  intro P
  exact ⟨(Clock.dim_bound _ _).trans (shear_rate hA ht hr hs hm),
    rfl,P.realized m,P.heights m⟩

#print axioms shear_size
#print axioms shear_rate
#print axioms shear_clock
end Cyclic.Orders.NearFour
end
