import OrdersCrossingDigitArrays
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds

/-! Count sample monomials with repetitions. A coefficient
of degree j at a letter of weight w has remaining weight
w minus j. Only coefficients of positive weight are kept. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}


abbrev Layer (w : Fin d → ℕ) (i : ℕ) := {a : Fin d // i ≤ w a}

abbrev Slots (w : Fin d → ℕ) (k m i : ℕ) :=
  Σ j : Fin (k-i+1), Sym (Fin m) j.val × Layer w (i+j.val)

def profile (w : Fin d → ℕ) (k A n : ℕ) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k → Fintype.card (Layer w i) ≤ A*n^(k-i)

theorem slots_card (w : Fin d → ℕ) (k m i : ℕ) :
    Fintype.card (Slots w k m i) =
      ∑ j : Fin (k-i+1), (m+j.val-1).choose j.val * Fintype.card (Layer w (i+j.val)) := by
  simp only [Slots,Fintype.card_sigma,Fintype.card_prod,Sym.card_sym_eq_choose,Fintype.card_fin]

lemma degree_bound (hn : 1 ≤ n) (hm : m ≤ A*n) (hj : j ≤ k) :
    (m+j-1).choose j ≤ (A+k)^k*n^j := by
  have hh : m+j-1 ≤ (A+k)*n := by
    have := Nat.le_mul_of_pos_right k hn
    rw [add_mul]
    omega
  have hl : (m+j-1).choose j ≤ (m+j-1)^j := Nat.choose_le_pow _ _
  refine (hl.trans (Nat.pow_le_pow_left hh j)).trans ?_
  rw [mul_pow]
  by_cases ha : 0 < A+k
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha hj)
  have hk : k = 0 := by omega
  rw [show j = k by omega]

#print axioms slots_card
#print axioms degree_bound

end Cyclic.Orders.Joint.ArrayLift
end
