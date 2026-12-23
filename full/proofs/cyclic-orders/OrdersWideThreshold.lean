import OrdersWideNoise

/-! The dual-width and digit-splitting estimates apply
to every rank in the enlarged range once the bit scale is large. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}

open Cyclic.Orders.NearFour.Extract
open Filter

lemma threshold_four (A C D : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ R, 1 ≤ R → R ≤ A*n^4 → Ready C D n R := by
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 5, eventually_small (2*(C+1)*A) 5,
    eventually_small ((32*rankCost C*A)^2) 8, eventually_small (D*(rankCost C*A+1)) 4]
    with n hn h1 h2 h3
  intro R hR hr
  refine ⟨hn,hR,?_,?_,?_⟩
  · refine (Nat.mul_le_mul_left (2*(C+1)*n) hr).trans ?_
    exact le_trans (le_of_eq (by ring)) h1
  · have h : (32*(rankCost C*R))^2 ≤ 2^n := by
      refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left _ hr)) 2).trans ?_
      exact le_trans (le_of_eq (by ring)) h2
    have h' : (2^(n/2))^2 ≤ (2:ℕ)^n := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      (by rw [mul_pow,sq (2^n)]; exact Nat.mul_le_mul h h')
  · refine le_trans ?_ h3
    rw [mul_assoc D,add_mul,one_mul,mul_assoc (rankCost C)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hr)
      (Nat.one_le_pow _ _ (by omega)))

#print axioms threshold_four
end Cyclic.Orders.Joint.Wide
end
