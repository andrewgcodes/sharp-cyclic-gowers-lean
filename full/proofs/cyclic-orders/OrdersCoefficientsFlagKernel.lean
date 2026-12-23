import OrdersCoefficientsFlagTranslate
import OrdersGowersFlagFourth

/-! Kernel testing of a mixed fourth moment in an arbitrary translated box. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {p r n m L : ℕ} [NeZero p]

namespace Shift

variable {w : ZMod p → ℝ} {U : Fin m → ZMod p}

def tone (w : ZMod p → ℝ) (ξ : ZMod p) : ℝ := (𝔼 t, (w t:ℂ)*chi ξ t).re

def measure (w : ZMod p → ℝ) (g : ZMod p → ℂ) (u : ZMod p) :=
  ∑ ξ, ‖hat g ξ‖^4 * tone w (ξ-u)

lemma tone_nonneg (hw : Kernel U n L w) (ξ : ZMod p) : 0 ≤ tone w ξ := by
  obtain ⟨a,ha,he⟩ := hw.fourier ξ
  rw [tone,he,Complex.ofReal_re]
  exact ha

lemma tone_le (hw : Kernel U n L w) (ξ : ZMod p) : tone w ξ ≤ 1 := by
  rw [tone,Complex.re_expect,← hw.mean]
  refine expect_le_expect fun t _ => ?_
  rw [Complex.re_ofReal_mul]
  exact mul_le_of_le_one_right (hw.pos t).le
    ((Complex.re_le_norm _).trans (norm_chi _ _).le)

lemma measure_lower (hw : Kernel U n L w) {P : Finset (ZMod p)}
    (hP : ∀ ξ ∈ P, InBox U n ξ) (g : ZMod p → ℂ) (u : ZMod p) :
    (∑ ξ ∈ P, ‖hat g (u+ξ)‖^4) / 2 ≤ measure w g u := by
  rw [measure,sum_div,← Equiv.sum_comp (Equiv.addLeft u)]
  simp only [Equiv.coe_addLeft,add_sub_cancel_left]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ P)
    (fun x _ _ => mul_nonneg (by positivity) (tone_nonneg hw x)))
  refine sum_le_sum fun ξ hξ => ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hw.high ξ (hP ξ hξ)) (by positivity)

lemma measure_upper (hw : Kernel U n L w) (g : ZMod p → ℂ) :
    measure w g 0 ≤ ∑ ξ ∈ univ.filter (InBox U L), ‖hat g ξ‖^4 := by
  rw [measure,sum_filter]
  refine sum_le_sum fun ξ _ => ?_
  rw [sub_zero]
  split_ifs with hξ
  · exact mul_le_of_le_one_right (by positivity) (tone_le hw ξ)
  · have he := not_ne_iff.mp (mt (hw.support ξ) hξ)
    rw [tone,he,Complex.zero_re,mul_zero]

def trial (g : ZMod p → ℂ) (u t a b : ZMod p) :=
  𝔼 x, fourthFn g a b t x * chi (-u) t

lemma measure_eq (g : ZMod p → ℂ) (u : ZMod p) :
    measure w g u = 𝔼 t, w t * 𝔼 a, 𝔼 b, (trial g u t a b).re := by
  simp only [trial,← Complex.re_expect,← expect_mul,fourth_raw,sum_mul,Complex.re_sum]
  simp only [mul_sum,expect_sum_comm,measure,tone,Complex.re_expect,mul_expect]
  refine sum_congr rfl fun ξ _ => ?_
  refine expect_congr rfl fun t _ => ?_
  rw [sub_eq_add_neg,Spectral.chi_plus,mul_assoc,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,mul_left_comm]

def test (G : X p r → ZMod p → ℂ) (u : X p r → ZMod p) (t a b : ZMod p) :=
  (𝔼 h, trial (G h) (u h) t a b).re

lemma test_eq (G : X p r → ZMod p → ℂ) (u : X p r → ZMod p) :
    (𝔼 h, measure w (G h) (u h)) =
      𝔼 t, w t * 𝔼 a, 𝔼 b, test G u t a b := by
  simp only [measure_eq,test,Complex.re_expect]
  rw [expect_comm]
  refine expect_congr rfl fun t _ => ?_
  rw [← mul_expect,expect_comm]
  congr 1
  refine expect_congr rfl fun a _ => ?_
  rw [expect_comm]

#print axioms test_eq
#print axioms measure_upper
#print axioms measure_lower
end Shift
end Cyclic.Orders.Flag
end
