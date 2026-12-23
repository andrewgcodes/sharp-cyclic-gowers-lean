import OrdersForward
import OrdersReturnProb
import OrdersCommonInduct

/-! All losses in accuracy are constant multiples. Multiplication
of the bit budgets only changes the exponent. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

theorem forward_induct (step : FaceStep) (k j a b : ℕ)
    (hj : j+2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) : Forward k j a b := by
  induction j generalizing a with
  | zero => exact terminal_forward (terminal k a b (by omega))
  | succ j ih =>
    have h := lower_induct step j a b
    exact forward_succ (by omega) (forward_one k (j+1) a b (by omega) (by omega) h)
      (forwardII k (j+1) a b (by omega) (by omega) ha hb h)
      (ih (a*(k-1)) (by omega) (Nat.mul_pos ha (by omega)))

lemma precision (k A B : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ {n : ℕ}, 2 ≤ n → A*n+1 ≤ n^q ∧
        (2:ℝ)^k * ((B:ℝ)*eps (n^q)) ≤ eps (A*n)/2 := by
  let t := 2^k*B
  let q := (A+t+1)+1
  refine ⟨q,by unfold q;omega,?_⟩
  intro n hn
  have hh : A*n+(t+1) ≤ n^q := by
    unfold q
    rw [pow_succ]
    have ht := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn (A+t+1))
    exact le_trans (by nlinarith : A*n+(t+1) ≤ (A+t+1)*n) (Nat.mul_le_mul_right _ ht)
  refine ⟨by omega,?_⟩
  have hc := dyadic_small t (Nat.le_refl (t+1))
  calc
    _ = (t:ℝ) * eps (n^q) := by simp [t,mul_assoc]
    _ ≤ t * eps (A*n+(t+1)) := mul_le_mul_of_nonneg_left (eps_le hh) (Nat.cast_nonneg t)
    _ = eps (A*n) * (t * eps (t+1)) := by rw [Return.eps_add];ring
    _ ≤ _ := by rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left hc (eps_pos _).le

#print axioms forward_induct
#print axioms precision
end Cyclic.Orders.Agreement
end
