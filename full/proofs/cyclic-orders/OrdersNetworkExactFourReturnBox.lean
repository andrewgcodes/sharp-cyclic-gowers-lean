import OrdersNetworkExactFourReturnTone

/-! Taking a second moment after smoothing puts every surviving
frequency in the support box of the original kernel. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n L : ℕ} [NeZero p] {w : ZMod p → ℝ} {γ : Fin d → ZMod p}
namespace Smoothing

def band (γ : Fin d → ZMod p) (L : ℕ) : Finset (ZMod p) :=
  univ.filter (InBox γ L)

lemma smooth_hat (w : ZMod p → ℝ) (f : ZMod p → ℂ) (ξ : ZMod p) :
    hat (smooth w f) ξ = hat f ξ * (𝔼 y, (w y:ℂ) * chi ξ y) := by
  rw [hat,mul_expect]
  simp only [smooth,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  calc _ = (w y:ℂ) * hat (fun x => f (y+x)) ξ := by
            rw [hat,mul_expect]
            exact expect_congr rfl fun x _ => by rw [add_comm x y,mul_assoc]
       _ = _ := by rw [shifted_hat];ring

lemma support_mass (hw : Kernel γ n L w) (f : ZMod p → ℂ) :
    (𝔼 x, ‖smooth w f x‖^2) ≤ ∑ ξ ∈ band γ L, ‖hat f ξ‖^2 := by
  rw [← parseval,band,sum_filter]
  refine sum_le_sum fun ξ _ => ?_
  rw [smooth_hat,norm_mul]
  by_cases h : InBox γ L ξ
  · rw [if_pos h]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply (RCLike.norm_expect_le (K:=ℂ)).trans
    apply le_trans _ hw.mean.le
    exact expect_le_expect fun y _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw.pos y).le,norm_chi,mul_one]
  rw [if_neg h,not_not.mp (mt (hw.support ξ) h),norm_zero,mul_zero]
  norm_num

lemma diag_bound (hw : Kernel γ n L w) (g : ZMod p → ℂ) :
    score w (fun _ => g) ≤
       𝔼 a, 𝔼 b, ∑ ξ ∈ band γ L, ‖hat (delta a (delta b g)) ξ‖^2 := by
  rw [score,← univ_product_univ,expect_product]
  simp only [mixed_self]
  exact expect_le_expect fun a _ => expect_le_expect fun b _ =>
    support_mass hw (delta a (delta b g))

#print axioms diag_bound
end Smoothing
end Cyclic.Orders.NearFour.Exact.Cubic
end
