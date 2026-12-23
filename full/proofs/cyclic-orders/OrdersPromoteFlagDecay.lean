import OrdersPromoteFlagPatch
import OrdersDropFlagFourier
import DenomScalarKernel

/-! Parseval on one nearest-neighbour difference controls a quadratic
frequency moment independently of the prime. -/
noncomputable section
namespace Cyclic.Orders.Flag.Fraction
open Finset NearFour.Exact Gowers
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p]

def label (k : ZMod p) : ℤ := k.val - (p:ℤ) * round ((k.val:ℝ)/p)

lemma label_cast (k : ZMod p) : (label k : ZMod p) = k := by simp [label]

lemma label_inj : Function.Injective (label (p := p)) := by
  intro i j h
  rw [← label_cast i,← label_cast j,h]

lemma label_norm (k : ZMod p) :
    4 * ((label k).natAbs:ℝ) ≤ p * ‖chi k 1 - 1‖ := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : chi k 1 = Denom.Scalar.phase ((k.val:ℝ)/p) := by
    rw [chi,mul_one,ZMod.stdAddChar_apply,ZMod.toCircle_apply,Denom.Scalar.phase]
    push_cast
    ring_nf
  have hh : ((label k).natAbs:ℝ) =
      (p:ℝ) * |(k.val:ℝ)/p - round ((k.val:ℝ)/p)| := by
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
    conv_rhs => lhs; rw [← abs_of_pos hp]
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hp.ne',label]
    push_cast
    rfl
  rw [he,hh,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Denom.Scalar.chord_lower _) hp.le

lemma diff_hat (f : ZMod p → ℂ) (k : ZMod p) :
    hat (fun x => f (x+1) - f x) k = hat f k * (chi k 1 - 1) := by
  rw [mul_sub,mul_one,← Cluster.shift]
  simp only [hat,sub_mul,expect_sub_distrib]

lemma gradient {f : ZMod p → ℂ} (hf : ∀ x, ‖f (x+1) - f x‖ ≤ 16/(p:ℝ)) :
    (∑ k, (((label k).natAbs:ℝ) * ‖hat f k‖)^2) ≤ 16 := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let g := fun x => f (x+1) - f x
  have hk (k : ZMod p) : ((label k).natAbs:ℝ) * ‖hat f k‖ ≤
      (p:ℝ)/4 * ‖hat g k‖ := by
    unfold g
    rw [diff_hat,norm_mul]
    linarith only [mul_le_mul_of_nonneg_right (label_norm k) (norm_nonneg (hat f k))]
  calc
    _ ≤ ∑ k, ((p:ℝ)/4 * ‖hat g k‖)^2 :=
      sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) (hk k) _
    _ = ((p:ℝ)/4)^2 * (𝔼 x, ‖g x‖^2) := by simp only [mul_pow,← mul_sum,parseval]
    _ ≤ ((p:ℝ)/4)^2 * (16/(p:ℝ))^2 := mul_le_mul_of_nonneg_left
      (expect_le univ_nonempty fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2) (by positivity)
    _ = 16 := by field_simp;ring

lemma weighted_energy {f : ZMod p → ℂ} (hb : Bdd f)
    (hf : ∀ x, ‖f (x+1) - f x‖ ≤ 16/(p:ℝ)) :
    (∑ k, ((((label k).natAbs:ℝ)+1)*‖hat f k‖)^2) ≤ 34 := by
  calc
    _ ≤ ∑ k, (2*(((label k).natAbs:ℝ)*‖hat f k‖)^2 + 2*‖hat f k‖^2) := by
      refine sum_le_sum fun k _ => ?_
      linarith only [sq_nonneg (((label k).natAbs:ℝ)*‖hat f k‖ - ‖hat f k‖)]
    _ ≤ 34 := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith only [gradient hf,spectrum_mass hb]

#print axioms weighted_energy
end Cyclic.Orders.Flag.Fraction
end
