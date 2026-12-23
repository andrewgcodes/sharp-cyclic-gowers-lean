import OrdersQuantDefs
import OrdersBinRep
import OrdersDenomMatrixRep
import OrdersPartnersCard

/-! Quantitative chart and coordinate bounds for the triangular
matrix target of the binomial representation. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
open scoped Classical
set_option autoImplicit false
variable {d : ℕ}

abbrev unitRaw (G : Model d) := Tri.raw (grade G) G.step (representation G).degree

structure UnitBound (G : Model d) (B : ℝ) : Prop where
  one : 1 ≤ B
  chart : (representation G).model.ChartBound B
  encode : ∀ R : ℝ, 1 ≤ R → ∀ x y : Vec (Tri.dim (grade G)), ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖(unitRaw G).encode x - (unitRaw G).encode y‖ ≤ B * R^G.step * ‖x-y‖
  decode : ∀ R : ℝ, 1 ≤ R → ∀ x y : Vec (Tri.dim (grade G)), ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖(unitRaw G).decode x - (unitRaw G).decode y‖ ≤ B * R^G.step * ‖x-y‖

namespace UnitBound
variable {G : Model d} {B : ℝ} (h : UnitBound G B)
include h

lemma encode_bound (R : ℝ) (hR : 1 ≤ R) (x : Vec (Tri.dim (grade G))) (hx : ‖x‖ ≤ R) :
    ‖(unitRaw G).encode x‖ ≤ B * R^(G.step+1) := by
  have he := h.encode R hR x 0 hx (by simpa using zero_le_one.trans hR)
  rw [Raw.encode_zero,sub_zero,sub_zero] at he
  rw [pow_succ,← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (zero_le_one.trans h.one) (pow_nonneg (zero_le_one.trans hR) _)))

lemma decode_bound (R : ℝ) (hR : 1 ≤ R) (x : Vec (Tri.dim (grade G))) (hx : ‖x‖ ≤ R) :
    ‖(unitRaw G).decode x‖ ≤ B * R^(G.step+1) := by
  have he := h.decode R hR x 0 hx (by simpa using zero_le_one.trans hR)
  rw [Raw.decode_zero,sub_zero,sub_zero] at he
  rw [pow_succ,← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (zero_le_one.trans h.one) (pow_nonneg (zero_le_one.trans hR) _)))

lemma encode_unit (x : Vec (Tri.dim (grade G))) (hx : ‖x‖ ≤ 1) :
    ‖(unitRaw G).encode x‖ ≤ B * ‖x‖ := by
  simpa using h.encode 1 le_rfl x 0 hx (by simp)

lemma decode_unit (x : Vec (Tri.dim (grade G))) (hx : ‖x‖ ≤ 1) :
    ‖(unitRaw G).decode x‖ ≤ B * ‖x‖ := by
  simpa using h.decode 1 le_rfl x 0 hx (by simp)

end UnitBound
#print axioms UnitBound.encode_bound
#print axioms UnitBound.decode_bound
end Cyclic.Orders.Nil.Bin
