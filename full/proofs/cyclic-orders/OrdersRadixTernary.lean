import OrdersRadixEncoding
import OrdersFibreExactFourCenter

/-! On the narrow box, the two digit sums and the final
difference all have absolute value strictly below half the
modulus. Thus the centered digits agree as integers. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}


def Narrow (z : Low p) : Prop := ∀ i, |center (z i)| ≤ 1/8

lemma Narrow.gate {z : Low p} (hz : Narrow z) : Rebase.gate z = 1 := by
  apply Rebase.window_full
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact hz i

lemma digit_ternary [NeZero p] {x y z : ZMod p} (hx : |center x| ≤ 1/8)
    (hy : |center y| ≤ 1/8) (hz : |center z| ≤ 1/8) :
    digit (x+y-z) = digit x + digit y - digit z := by
  have hxy : |center x + center y| ≤ 1/4 :=
    (abs_add_le _ _).trans (by linarith)
  have h₁ := NearFour.Exact.center_add (hxy.trans_lt (by norm_num : (1:ℝ)/4 < 1/2))
  have h₂ : |center (x+y) - center z| < 1/2 := by
    rw [h₁]
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_neg]
    linarith
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_sub,Int.cast_add,digit_real,digit_real,digit_real,digit_real,
    NearFour.Exact.center_sub h₂,h₁,mul_sub,mul_add]

theorem shift_ternary [NeZero p] {x y z : Low p}
    (hx : Narrow x) (hy : Narrow y) (hz : Narrow z) :
    shift (x+y-z) = shift x + shift y - shift z := by
  simp only [shift,Pi.sub_apply,Pi.add_apply,
    digit_ternary (hx 0) (hy 0) (hz 0),digit_ternary (hx 1) (hy 1) (hz 1)]
  ring

#print axioms Narrow.gate
#print axioms digit_ternary
#print axioms shift_ternary

end Cyclic.Orders.Joint.Radix
end
