import OrdersShortQuantRaw
import OrdersCoordQuantDefs

/-! Applying the polynomial decoding chart to the raw forward estimate. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {M R : ℝ}

/-- The extra exponent accounts for the chart coefficient, the input
radius raised to the step, and the raw Lipschitz bound. -/
def orderedExp (k C : ℕ) : ℕ := C + rawExp k * k + rawExp k

lemma orderedExp_pos (k C : ℕ) : 1 ≤ orderedExp k C :=
  (rawExp_pos k).trans (Nat.le_add_left _ _)

theorem ordered_estimate (h : G.ChartBound M) {C : ℕ}
    (hu : UnitBound G ((2*((d:ℝ)+1))^C)) (hr : 1 ≤ R)
    {x y : Vec d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(representation G).hom.toFun x‖ ≤ (2*((d:ℝ)+1)*M*R)^(orderedExp G.step C) ∧
    ‖(representation G).hom.toFun x - (representation G).hom.toFun y‖ ≤
      (2*((d:ℝ)+1)*M*R)^(orderedExp G.step C) * ‖x-y‖ := by
  let A := 2*((d:ℝ)+1)*M*R
  let S := A^(rawExp G.step)
  have hA : 2*((d:ℝ)+1) ≤ A := (quant_base d h.one hr).1
  have ha : 1 ≤ A := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs : 1 ≤ S := one_le_pow₀ ha
  obtain ⟨h₁,h₂⟩ := raw_estimate h hr hx hy
  have h₃ := (raw_estimate h hr hy hx).1
  have he : A^(orderedExp G.step C) = A^C * S^G.step * S := by
    unfold orderedExp
    rw [pow_add,pow_add,pow_mul]
  have hcoef := pow_le_pow_left₀ (by positivity) hA C
  change ‖_‖ ≤ A^(orderedExp G.step C) ∧ ‖_‖ ≤ A^(orderedExp G.step C) * ‖x-y‖
  rw [he]
  constructor
  · apply (hu.decode_bound S hs _ h₁).trans
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
  · apply (hu.decode S hs _ _ h₁ h₃).trans
    rw [mul_assoc (A^C * _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity)) h₂
      (norm_nonneg _) (by positivity)

#print axioms ordered_estimate
end Cyclic.Orders.Nil.Bin
end
