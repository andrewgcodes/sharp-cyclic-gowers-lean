import OrdersPoolOverlap

/-! Use the common entropy bound on all convolution powers.
The smoothing exponent is chosen before the shifts. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {m : ℕ} {J ε : ℝ}

theorem power (Z : Law G) (hH : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 → (convPow Z j).H ≤ J)
    (hε : 0 ≤ ε) (h : 36*J < m*ε^2) :
    ∃ Y : Law G, Y.H ≤ J ∧ ∀ v, variation Z v ≤ 1/3 → variation Y v ≤ ε := by
  suffices ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ 36*(convPow Z j).cost Z ≤ ε^2 by
    obtain ⟨j,hj,hj',hc⟩ := this
    exact ⟨_,hH j hj (by omega),fun _ hv => amplified hε hv hc⟩
  by_contra! hh
  have H (j : ℕ) (hj : j ≤ m) : j*ε^2 ≤ 36*(convPow Z (j+1)).H := by
    induction j with
    | zero => simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 36) (convPow Z 1).H_nonneg
    | succ j ih =>
      have hs := hh (j+1) (Nat.succ_pos _) hj
      rw [Law.cost,← NearFour.convPow_succ] at hs
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [hs,ih (by omega)]
  linarith only [h,H m le_rfl,hH (m+1) (by omega) le_rfl]

#print axioms power
end Cyclic.Orders.Joint.Pool
end
