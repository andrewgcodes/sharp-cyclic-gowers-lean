import OrdersApexExactFourWeylTensor
import OrdersApexExactFourWeylUpper

/-! Quadratic symmetry with one common frequency offset. A direct
tensor calculation gives the fourth power for every cyclic modulus. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Gowers Finset
open scoped ComplexConjugate BigOperators
set_option autoImplicit false

namespace Weyl
variable {p : ℕ} [NeZero p]

theorem quadratic {f : ZMod p → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {w : ZMod p → ℝ} (hw : ∀ y, 0 ≤ w y) (hm : (𝔼 y, w y) = 1)
    (l : ZMod p → ZMod p) (α : ZMod p) {κ : ℝ} (hk : 0 < κ)
    (hh : κ ≤ 𝔼 t, w t * ‖hat (delta t f) (l t + α)‖^2) :
    κ^4 ≤ 𝔼 t, 𝔼 s, w t * w s *
      ‖𝔼 v, (w v:ℂ) * chi (l t-l s) v * conj (chi (t-s) (l v))‖ := by
  let H := fun t => hat (delta t f) (l t + α)
  let a := fun t => (w t:ℂ) * orient (H t)
  have ha (t) : ‖a t‖ ≤ w t := by
    rw [show a t = _ * _ from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw t)]
    exact mul_le_of_le_one_right (hw t) (orient_norm _)
  have halign : (𝔼 i, a i * (𝔼 x, row f l α i x * f x)^2) =
      (↑(𝔼 t, w t * ‖H t‖^2) : ℂ) := by
    rw [Complex.ofReal_expect]
    apply expect_congr rfl
    intro t _
    rw [← row_hat]
    change (w t:ℂ) * orient (H t) * H t ^ 2 = _
    rw [mul_assoc,orient_mul,Complex.ofReal_mul]
  have hlow := gram_square (row f l α) a f hf
  rw [halign,Complex.norm_real,Real.norm_of_nonneg (hk.le.trans hh)] at hlow
  simp only [tensor] at hlow
  have hup := average_bound (twist l) hw hm ha (factor f l) (factor_bound f l hf)
  have htest : test w (twist l) =
      𝔼 t, 𝔼 s, w t * w s *
        ‖𝔼 v, (w v:ℂ) * chi (l t-l s) v * conj (chi (t-s) (l v))‖ := by
    simp only [test,mul_assoc,twist_diff]
  rw [← htest,show (4:ℕ) = 2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ hk.le hh 2).trans hlow) 2).trans hup

end Weyl

theorem quadratic_weyl : QuadraticWeyl := by
  intro p _ _ f hf w hw hm l α κ hk hh
  exact Weyl.quadratic hf hw hm l α hk hh

#print QuadraticWeyl
#print axioms Weyl.quadratic
#print axioms quadratic_weyl
end Cyclic.Orders.NearFour.Exact
end
