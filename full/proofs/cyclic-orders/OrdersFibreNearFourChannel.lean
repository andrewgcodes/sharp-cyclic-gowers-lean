import OrdersFibreNearFourChannelUpper

/-! A single fourth-moment law supports every short partition. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

open Fourier

theorem fourier_channel : FourierChannel := by
  refine ⟨32,by decide,?_⟩
  intro n hn G _ _ hG S hS hd
  have hd' : ((S+S).card:ℝ) ≤ (2:ℝ)^n*S.card := by exact_mod_cast hd
  refine ⟨weight S hS,?_,?_,?_⟩
  · apply (rd_weight S hS (2^n) (by positivity) hd').trans
    rw [Real.log_pow]
    have hh : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
    linarith [Nat.cast_nonneg (α:=ℝ) n,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n)]
  · intro X _ u hu P he
    have hu' : ((S.image u).card:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hu
    exact_mod_cast Channel.cost_dyadic hn hG hS hd' u hu' P he
  · intro P m h
    refine le_trans ?_ (Channel.converse hS hd' P h)
    exact one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(4*(n+m)))
      (pow_le_pow_right₀ (by norm_num) (by omega))

#print FourierChannel
#print axioms fourier_channel
end Cyclic.Orders.NearFour
end
