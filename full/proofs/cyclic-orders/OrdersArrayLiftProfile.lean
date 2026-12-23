import OrdersArrayLiftLayers

/-! A degree j sample monomial costs j weight levels.
Its multiplicity is absorbed by the smaller size of the
corresponding higher layer of the original model. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}


def layerCost (k A : ℕ) := (k+1)*((A+k)^k*A)

theorem profile.term (h : profile w k A n) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (hi : 1 ≤ i) (hik : i ≤ k) (j : Fin (k-i+1)) :
    (m+j.val-1).choose j.val * Fintype.card (Layer w (i+j.val)) ≤
      ((A+k)^k*A)*n^(k-i) := by
  have hj := j.isLt
  have hp := h (i+j.val) (by omega) (by omega)
  have hb := degree_bound hn hm (show j.val ≤ k by omega)
  refine (Nat.mul_le_mul hb hp).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_add,show j.val + (k-(i+j.val)) = k-i by omega]

theorem profile.slots (h : profile w k A n) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (hi : 1 ≤ i) (hik : i ≤ k) :
    Fintype.card (Slots w k m i) ≤ layerCost k A*n^(k-i) := by
  rw [slots_card]
  refine (sum_le_sum (s:=univ) (fun j _ => h.term hn hm hi hik j)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,layerCost,mul_assoc (k+1)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem profile.dimension (h : profile w k A n) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (hk : 1 ≤ k) :
    Fintype.card (Slots w k m 1) ≤ layerCost k A*n^(k-1) :=
  h.slots hn hm le_rfl hk

#print axioms profile.term
#print axioms profile.slots
#print axioms profile.dimension

end Cyclic.Orders.Joint.ArrayLift
end
