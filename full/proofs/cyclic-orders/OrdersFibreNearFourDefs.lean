import OrdersNearFourDefs
import GowersChoice
import ControlPeriodChar

/-! Fractional characters with the two nonzero terms of the periodized
tent written explicitly. Frequency is measured in grid units. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p : ℕ} [NeZero p]

open Control.Period (phase_norm phase_step)

def phi (α : ℝ) (y : ZMod p) : ℂ :=
  let t := (y.val : ℝ)/p
  (↑(1-t):ℂ) * e (α*t) + (↑t:ℂ) * e (α*(t-1))

lemma grid_scale (y : ZMod p) : (y.val:ℝ)/p ∈ Set.Ico (0:ℝ) 1 := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  exact ⟨by positivity,(div_lt_one hp).mpr (Nat.cast_lt.mpr y.val_lt)⟩

theorem phi_bound (α : ℝ) (y : ZMod p) : ‖phi α y‖ ≤ 1 := by
  obtain ⟨ht,ht'⟩ := grid_scale y
  unfold phi
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,phase_norm,phase_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'.le),abs_of_nonneg ht]
  linarith

lemma phase_sum (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,Complex.ofReal_add,mul_add,Complex.exp_add]; rfl

lemma phase_lip (x y : ℝ) : ‖e x - e y‖ ≤ 8*|x-y| := by
  have he : e x - e y = (e (x-y) - 1) * e y := by
    rw [sub_mul,← phase_sum,sub_add_cancel,one_mul]
  rw [he,norm_mul,phase_norm,mul_one]
  simpa only [Real.norm_eq_abs,show (2:ℝ)^3 = 8 by norm_num] using phase_step (x-y)

theorem phi_lip (α β : ℝ) (y : ZMod p) : ‖phi α y - phi β y‖ ≤ 8 * |α-β| := by
  obtain ⟨ht,ht'⟩ := grid_scale y
  have ha (t : ℝ) (h : |t| ≤ 1) : ‖e (α*t) - e (β*t)‖ ≤ 8*|α-β| := by
    apply (phase_lip _ _).trans
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h) (by norm_num)
  have hu := sub_nonneg.mpr ht'.le
  unfold phi
  dsimp only
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hu,abs_of_nonneg ht]
  have h₁ := mul_le_mul_of_nonneg_left (ha _ (by rw [abs_of_nonneg ht]; exact ht'.le)) hu
  have h₂ := mul_le_mul_of_nonneg_left
    (ha ((y.val:ℝ)/p-1) (abs_le.mpr ⟨by linarith,by linarith⟩)) ht
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma phase_integer (m : ℤ) (y : ZMod p) :
    e ((m:ℝ) * ((y.val:ℝ)/p)) = chi (m : ZMod p) y := by
  have h0 : ((m - ((m : ZMod p).val : ℤ) : ℤ) : ZMod p) = 0 := by simp
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hr : (m:ℝ) - (↑(m : ZMod p).val : ℝ) = (p:ℝ)*q := by exact_mod_cast hq
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [chi_val,show (m:ℝ) * ((y.val:ℝ)/p) =
    (↑(m : ZMod p).val:ℝ)*y.val/p + (↑(q*(y.val:ℤ)):ℝ) by
      rw [sub_eq_iff_eq_add.mp hr]; push_cast; field_simp; ring,e_int]

theorem phi_add_int (α : ℝ) (m : ℤ) (y : ZMod p) :
    phi (α+m) y = phi α y * chi (m : ZMod p) y := by
  have he (t : ℝ) : e ((m:ℝ)*(t-1)) = e (m*t) := by
    rw [mul_sub,mul_one,sub_eq_add_neg,← Int.cast_neg,e_int]
  simp only [phi,add_mul,phase_sum,he,phase_integer,mul_assoc]

theorem phi_int (m : ℤ) (y : ZMod p) : phi (m:ℝ) y = chi (m : ZMod p) y := by
  have hz : phi 0 y = 1 := by simp [phi,e]
  simpa only [zero_add,hz,one_mul] using phi_add_int 0 m y

theorem phi_character {α : ℝ} {ξ : ZMod p} (h : ∃ n : ℤ, α = (ξ.val:ℝ)+n*p) :
    phi α = chi ξ := by
  obtain ⟨n,rfl⟩ := h
  ext y : 1
  have he : (ξ.val:ℝ)+n*p = ((↑ξ.val+n*(p:ℤ):ℤ):ℝ) := by push_cast; rfl
  rw [he,phi_int]
  simp

#print axioms phi_bound
#print axioms phi_lip
#print axioms phi_character
end Cyclic.Orders.NearFour
end
