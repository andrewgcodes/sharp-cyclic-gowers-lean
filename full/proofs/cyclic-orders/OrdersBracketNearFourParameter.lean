import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At dyadic level m, two copies of m+1 bits cover A*n and
three copies cover n³. The combined exponent for the convolution
power is then 48*(m+1)². -/
namespace Cyclic.Orders.NearFour.Kernel
set_option autoImplicit false

lemma dyadic_square (m : ℕ) (hm : 16 ≤ m) : 48*(m+1)^2 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2:ℕ) m]
    nlinarith

theorem parameters (A : ℕ) (_hA : 1 ≤ A) :
    ∃ N : ℕ, ∀ n : ℕ, 2 ≤ n → N ≤ n → ∃ s q : ℕ,
      A*n ≤ 2^s ∧ 16 ≤ q ∧ n^3 ≤ q ∧ (s+10)^2 ≤ q ∧ (q^8)^s ≤ 2^n := by
  refine ⟨max A (2^16),?_⟩
  intro n hn hN
  obtain ⟨ha,h₀⟩ := max_le_iff.mp hN
  let m := Nat.log 2 n
  have hm : 16 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) h₀
  have h₁ : 48*(m+1)^2 ≤ n :=
    (dyadic_square m hm).trans (Nat.pow_log_le_self 2 (by omega))
  have h₂ : n ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have h₃ : n^3 ≤ (2^(m+1))^3 := Nat.pow_le_pow_left h₂ 3
  have h₄ : n ≤ (2^(m+1))^3 := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans h₃
  refine ⟨2*(m+1),(2^(m+1))^3,?_,?_,h₃,?_,?_⟩
  · rw [Nat.mul_comm 2, pow_mul, sq]
    exact Nat.mul_le_mul (ha.trans h₂) h₂
  · exact (show 16 ≤ n by omega).trans h₄
  · exact (show (2*(m+1)+10)^2 ≤ 48*(m+1)^2 by nlinarith).trans (h₁.trans h₄)
  · rw [← pow_mul,← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (le_of_eq (by ring)) h₁

#print axioms dyadic_square
#print axioms parameters
end Cyclic.Orders.NearFour.Kernel
