import OrdersFibreExactFourKernelDefs
import ControlPeriodChar
import GowersExtraction

/-! Centered lifts agree literally on all small, non-wrapping
additions and integral multiples. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}

variable [NeZero p]

lemma center_circle (x : ZMod p) : (center x : UnitAddCircle) = ZMod.toAddCircle x := by
  rw [center,AddCircle.coe_sub,ZMod.toAddCircle_apply,sub_eq_self]
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨round ((x.val:ℝ)/p),by rw [zsmul_eq_mul,mul_one]⟩

lemma center_unique {x : ZMod p} {t : ℝ} (he : ZMod.toAddCircle x = (t:UnitAddCircle))
    (ht : |t| < 1/2) : center x = t := by
  have hx : center x ∈ Set.Ico (-(1/2):ℝ) (-(1/2)+1) := by
    obtain ⟨h₁,h₂⟩ := (round_eq_iff (x := (x.val:ℝ)/p)).mp rfl
    rw [center,Set.mem_Ico]; constructor <;> linarith
  have ht' : t ∈ Set.Ico (-(1/2):ℝ) (-(1/2)+1) := by
    rw [abs_lt] at ht
    rw [Set.mem_Ico]; constructor <;> linarith
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx ht').mp ((center_circle x).trans he)

lemma center_add {x y : ZMod p} (h : |center x + center y| < 1/2) :
    center (x+y) = center x + center y := by
  exact center_unique (by rw [map_add,AddCircle.coe_add,center_circle,center_circle]) h

lemma center_sub {x y : ZMod p} (h : |center x - center y| < 1/2) :
    center (x-y) = center x - center y := by
  exact center_unique (by rw [map_sub,AddCircle.coe_sub,center_circle,center_circle]) h

lemma center_nsmul (j : ℕ) (x : ZMod p) (h : |(j:ℝ) * center x| < 1/2) :
    center (j • x) = j * center x := by
  apply center_unique _ h
  rw [map_nsmul,← nsmul_eq_mul,AddCircle.coe_nsmul,center_circle]

lemma center_zsmul (j : ℤ) (x : ZMod p) (h : |(j:ℝ) * center x| < 1/2) :
    center (j • x) = j * center x := by
  apply center_unique _ h
  rw [map_zsmul,← zsmul_eq_mul,AddCircle.coe_zsmul,center_circle]

theorem chi_center (a x : ZMod p) : chi a x = e (center (a*x)) := by
  obtain ⟨z,hz⟩ := center_congruent (a*x)
  rw [sub_eq_iff_eq_add.mp hz, add_comm (z:ℝ),e_int]
  rw [chi,ZMod.stdAddChar_apply,ZMod.toCircle_apply,e]
  push_cast
  ring_nf

lemma chi_center_le (a x : ZMod p) : ‖chi a x - 1‖ ≤ 8 * |center (a*x)| := by
  rw [chi_center]
  simpa only [Real.norm_eq_abs,show (2:ℝ)^3 = 8 by norm_num] using
    Control.Period.phase_step (center (a*x))

lemma chi_center_re (a x : ZMod p) :
    (chi a x).re ≤ 1 - 8 * |center (a*x)|^2 := by
  let t := center (a*x)
  have ht : |t| ≤ 1/2 := center_bound _
  have he : chi a x = Complex.exp (↑(2*Real.pi*t)*Complex.I) := by
    rw [chi_center,e]
    unfold t; push_cast; ring_nf
  rw [he,Complex.exp_ofReal_mul_I_re]
  have h : |2*Real.pi*t| ≤ Real.pi := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  apply (Real.cos_le_one_sub_mul_cos_sq h).trans_eq
  change _ = 1-8*|t|^2
  rw [sq_abs]
  have := Real.pi_pos
  field_simp
  ring

#print axioms center_nsmul
#print axioms chi_center_re
end Cyclic.Orders.NearFour.Exact
end
