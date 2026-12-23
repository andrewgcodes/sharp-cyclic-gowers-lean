import OrdersGowersFlagFourth
import OrdersGowersFlagScore

/-! Interchange the auxiliary averages only after a phase is fixed.
It depends on the displacement and the cube steps, never on the two
independent auxiliary translates. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r m : ℕ} [NeZero p]

theorem fourth_weight (γ : Fin m → ZMod p) (w : ZMod p → ℝ) (f : ZMod p → ℂ)
    (h : X p r) (V : Vec m →ₗ[ℝ] ℝ) :
    (𝔼 t, w t * ((𝔼 a, 𝔼 b, avg (fourthFn f a b t) h) * e (-V (centered γ t))).re) =
      Weights.weighted γ w (fun ξ => ‖hat (der f h) ξ‖^4) V := by
  simp only [fourth,Weights.weighted,Test.tone,sum_mul,Complex.re_sum,mul_sum,expect_sum_comm]
  apply sum_congr rfl
  intro ξ _
  rw [Complex.re_expect,mul_expect]
  apply expect_congr rfl
  intro t _
  rw [mul_assoc,Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_left_comm]
  rfl

theorem mean_eq_score (γ : Fin m → ZMod p) (w : ZMod p → ℝ) (f : ZMod p → ℂ)
    (V : X p r → Vec m →ₗ[ℝ] ℝ) :
    testMean γ w f V = Weights.score γ w (der f) V := by
  unfold testMean Weights.score
  simp_rw [← fourth_weight γ w f]
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro t _
  rw [← mul_expect]
  congr 1
  simp only [expect_mul,Complex.re_expect]
  conv_rhs =>
    rw [expect_comm]
    arg 2
    ext a
    rw [expect_comm]

#print axioms mean_eq_score
end Cyclic.Orders.Flag
end
