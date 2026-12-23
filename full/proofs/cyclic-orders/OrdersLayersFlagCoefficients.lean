import OrdersNearFourDefs
import Mathlib.Data.Nat.Factorial.Basic

/-! A primitive coefficient is the signed integral of a pure power.
Two adjacent primitive coefficients give the skew coefficient. -/
noncomputable section
namespace Cyclic.Orders.Flag
set_option autoImplicit false

def coeff (j : ℕ) : ℝ := (-1:ℝ)^j / (((j:ℝ)+1)*(j+2))

theorem coeff_abs (j : ℕ) : |coeff j| ≤ 1 := by
  rw [coeff,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (by positivity : 0 < ((j:ℝ)+1)*(j+2))]
  rw [div_le_iff₀ (by positivity),one_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem coeff_integer {j r : ℕ} (hj : j < r) :
    ∃ z : ℤ, (Nat.factorial (r+1):ℝ) * coeff j = z := by
  have hd : (j+1)*(j+2) ∣ Nat.factorial (r+1) := by
    apply dvd_trans _ (Nat.factorial_dvd_factorial (show j+2 ≤ r+1 by omega))
    rw [Nat.factorial_succ,Nat.factorial_succ]
    exact ⟨j.factorial,by ring⟩
  obtain ⟨q,hq⟩ := hd
  refine ⟨(q:ℤ)*(-1)^j,?_⟩
  rw [hq,coeff]
  push_cast
  field_simp

namespace Primitive

def coef (j : ℕ) : ℝ := (-1:ℝ)^j / ((j:ℝ)+1)

theorem coef_pair (j : ℕ) : coef j + coef (j+1) = coeff j := by
  rw [coef,coef,coeff,pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem coef_step (j : ℕ) : coef (j+1) + ((j:ℝ)+1)*coeff j = 0 := by
  rw [coef,coeff,pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

#print axioms coeff_integer
#print axioms coeff_abs
end Primitive
end Cyclic.Orders.Flag
end
