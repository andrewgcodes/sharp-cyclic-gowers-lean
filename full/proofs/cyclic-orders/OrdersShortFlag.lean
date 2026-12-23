import OrdersShortFlagDefs
import OrdersShortExactFour

/-! The dyadic lattice estimate is quadratic in the binary logarithm
of the rank. For rank at most A t^k the exponent A + k t suffices. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour.Exact.FlagBasis
set_option autoImplicit false

private lemma flag_rate (A k t : ℕ) (ht : 2 ≤ t) :
    (A+k*t+3)*(2+4*(A+k*t)) ≤ (A+k+3)*(2+4*(A+k))*t^2 := by
  have h : A+k*t ≤ (A+k)*t := by
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
  calc
    _ ≤ ((A+k+3)*t)*((2+4*(A+k))*t) := by
      apply Nat.mul_le_mul <;> linarith
    _ = _ := by ring

theorem seysen (k : ℕ) : Seysen k := by
  intro A _
  refine ⟨(A+k+3)*(2+4*(A+k)),Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro t ht E h h' h'' r hr Λ hfin hdim
  have hq : r ≤ 2^(A+k*t) := hr.trans (by
    rw [pow_add,mul_comm k,pow_mul]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  obtain ⟨b,c,hb,hc,he,hp,hv,hδ⟩ := from_space (Λ := Λ) hfin hdim hq
  refine ⟨b,c,hb,hc,he,hp,?_,hδ⟩
  intro i x
  exact (hv i x).trans (mul_le_mul_of_nonneg_right ((distortion_dyadic hq).trans
    (pow_le_pow_right₀ (by norm_num) (flag_rate A k t ht))) (norm_nonneg x))

#print axioms seysen
end Cyclic.Orders.Flag
end
