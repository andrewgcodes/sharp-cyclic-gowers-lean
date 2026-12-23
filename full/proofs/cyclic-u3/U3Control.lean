import U3ControlTransfer
import ControlPeriodTransfer

/-!
# Linear logarithmic dimension at every cyclic order

Only the large-prime statement is an input. Neither the threshold in
that statement nor the group order occurs in the quantitative losses.
-/
noncomputable section
namespace Cyclic.U3
open Gowers
set_option autoImplicit false

namespace Period

lemma scale {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    1 ≤ Real.logb 2 (2/δ) ∧ ∃ n : ℕ, 2 ≤ n ∧ (n:ℝ) ≤ Real.logb 2 (2/δ)*13 ∧
      1/(2:ℝ)^n ≤ δ/2048 ∧ (δ/2)^13 ≤ 1/(2:ℝ)^n := by
  obtain ⟨h1,n,hn,hle,hd,hcorr⟩ := Control.Period.choose_scale hδ hu
  refine ⟨h1,n+1,by omega,by push_cast;linarith,?_,?_⟩
  · rw [pow_succ,← one_div_mul_one_div]
    linarith
  rw [show (13:ℕ) = 12+1 by decide,pow_succ (δ/2),pow_succ (2:ℝ)]
  exact (mul_le_mul hcorr (by linarith : δ/2 ≤ 1/2) (by positivity)
    (by positivity)).trans_eq (by rw [one_div_mul_one_div])

lemma dimension {t : ℝ} {n : ℕ} (h1 : 1 ≤ t) (hn : (n:ℝ) ≤ t*13) (C : ℕ) :
    ((2*(C*n)+1 : ℕ):ℝ) ≤ ↑(13*(2*C+9) : ℕ) * t := by
  push_cast
  linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) C)]

end Period

/-- The exact cyclic endpoint, on products of the standard three-dimensional
Heisenberg group, with the sum of the two readout norms at most one. -/
theorem upper_of_prime
    (hprime : ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ (p : ℕ) [NeZero p],
      Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ, (∀ x, ‖f x‖ ≤ 1) →
        1/(2:ℝ)^n ≤ Gowers.U 3 f → ∃ B, Test (C*n) ((2:ℝ)^(C*n)) B ∧
          1/(2:ℝ)^(C*n) ≤ Gowers.corr f B) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 3 f →
        ∃ D : ℕ, (D:ℝ) ≤ C * Real.logb 2 (2/δ) ∧ Target D ((δ/2)^C) f := by
  obtain ⟨C,hC⟩ := hprime
  refine ⟨13*(2*C+9),by omega,?_⟩
  intro N _ δ hδ hu f hf h
  obtain ⟨h1,n,hn,hle,hd,hcorr⟩ := Period.scale hδ hu
  refine ⟨_,Period.dimension h1 hle C,?_⟩
  apply (Period.dyadic (C := C) hC hn hd hf h).mono le_rfl
  rw [pow_mul,pow_mul (2:ℝ),← one_pow (2*C+9) (M := ℝ),← div_pow]
  exact pow_le_pow_left₀ (by positivity) hcorr _

#print axioms Period.scale
#print axioms upper_of_prime
end Cyclic.U3
