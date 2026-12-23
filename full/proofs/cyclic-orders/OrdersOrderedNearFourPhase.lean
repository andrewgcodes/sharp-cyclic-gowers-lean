import GowersExtraction
import OrdersOrderedNearFourPatch
import Mathlib.Analysis.SpecialFunctions.Complex.Log
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace Torsion
open Gowers (e)
open scoped Real

def phase : AddChar ℝ ℂ where
  toFun := e
  map_zero_eq_one' := by simp [e]
  map_add_eq_mul' := by intro x y;rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase_inj {x y : ℝ} (h : phase x = phase y) (h₁ : x-y < 1) (h₂ : y-x < 1) :
    x = y := by
  change e x = e y at h
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have he : x = y + m := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,Complex.ofReal_intCast]
    apply mul_left_cancel₀ (show (2:ℂ)*Real.pi*Complex.I ≠ 0 by
      exact mul_ne_zero (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
    rw [mul_add,mul_comm _ (m:ℂ)]
    exact hm
  have hl : (-1:ℤ) < m := by exact_mod_cast (show (-1:ℝ) < m by linarith)
  have hu : m < (1:ℤ) := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
  rw [show m = 0 by omega,Int.cast_zero,add_zero] at he
  exact he

def turns (z : ℂ) := z.arg / (2*π)

theorem exp_turns (z : ℂ) (hz : ‖z‖ = 1) : phase (turns z) = z := by
  change e (turns z) = z
  rw [e,turns,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have h : (2:ℂ)*π*Complex.I*(z.arg/(2*π)) = z.arg*Complex.I := by
    have := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [h]
  simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem exp_fract (z : ℂ) (hz : ‖z‖ = 1) : phase (Int.fract (turns z)) = z := by
  change e (Int.fract (turns z)) = z
  rw [← Gowers.e_int _ ⌊turns z⌋,Int.fract_add_floor]
  exact exp_turns z hz

theorem short_turns (z : ℂ) (hz : ‖z‖ = 1) (h : ‖z - 1‖ ≤ 1/32) :
    |turns z| ≤ 1/8 := by
  have he : Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
    rw [mul_comm]
    simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  have hh := Complex.norm_exp_I_mul_ofReal_sub_one z.arg
  rw [he,Real.norm_eq_abs,abs_mul,show |(2:ℝ)|=2 by norm_num] at hh
  have hu : |z.arg / 2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨z.neg_pi_lt_arg.le,z.arg_le_pi⟩) (by norm_num)
  have hl := Real.mul_abs_le_abs_sin hu
  rw [turns,abs_div,abs_of_pos (by positivity : 0 < 2*π),div_le_iff₀ (by positivity)]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,
    div_le_iff₀ Real.pi_pos] at hl
  nlinarith only [h,hh,hl,Real.pi_pos]

variable [AddCommGroup G]

theorem detects {J : Type} [Fintype J] (χ : Dual G) (y : J → G)
    (v : J → ℝ) (hv : ∀ i, phase (v i) = χ (y i)) (w : J → ℤ)
    (hw : ∑ i, w i • v i = 0) : χ (∑ i, w i • y i) = 1 := by
  have he (S : Finset J) : χ (∑ i ∈ S, w i • y i) = phase (∑ i ∈ S, w i • v i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
        ih,AddChar.map_zsmul_eq_zpow,AddChar.map_zsmul_eq_zpow,hv]
  rw [he,hw,AddChar.map_zero_eq_one]

theorem equal_pair (χ : Dual G) {x y z w : G} {a b c d l : ℝ}
    (ha : phase a = χ x) (hb : phase b = χ y) (hc : phase c = χ z) (hd : phase d = χ w)
    (h1 : a ∈ Set.Icc l (l+1/4)) (h2 : b ∈ Set.Icc l (l+1/4))
    (h3 : c ∈ Set.Icc l (l+1/4)) (h4 : d ∈ Set.Icc l (l+1/4))
    (he : x+y=z+w) : a+b=c+d := by
  have h : phase (a+b) = phase (c+d) := by
    rw [phase.map_add_eq_mul,phase.map_add_eq_mul,ha,hb,hc,hd,← χ.map_add_eq_mul,
      ← χ.map_add_eq_mul,he]
  apply phase_inj h <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

end Torsion
end Cyclic.Orders.NearFour
end
