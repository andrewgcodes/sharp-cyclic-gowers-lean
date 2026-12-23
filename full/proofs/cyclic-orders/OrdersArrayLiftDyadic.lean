import OrdersArrayLiftMetricCurve

/-! Track nonnegative quantities bounded by two to a
constant multiple of the bit scale. Fixed sums, products
and powers preserve this form of bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {B r : ℕ} {x y : ℝ}


def DyadicBound (n A : ℕ) (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ (2:ℝ)^(A*n)

lemma DyadicBound.constant (hn : 1 ≤ n) (A : ℕ) : DyadicBound n A A := by
  refine ⟨by positivity,?_⟩
  exact_mod_cast ((Nat.lt_two_pow_self (n:=A)).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right A hn)))

lemma DyadicBound.scale (n : ℕ) : DyadicBound n 1 n := by
  refine ⟨by positivity,?_⟩
  rw [one_mul]
  exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le

lemma DyadicBound.mul (hx : DyadicBound n A x) (hy : DyadicBound n B y) :
    DyadicBound n (A+B) (x*y) := by
  refine ⟨mul_nonneg hx.1 hy.1,?_⟩
  rw [add_mul,pow_add]
  exact mul_le_mul hx.2 hy.2 hy.1 (by positivity)

lemma DyadicBound.pow (hx : DyadicBound n A x) (k : ℕ) :
    DyadicBound n (A*k) (x^k) := by
  refine ⟨pow_nonneg hx.1 _,?_⟩
  rw [mul_right_comm A k n,pow_mul]
  exact pow_le_pow_left₀ hx.1 hx.2 _

lemma DyadicBound.add (hx : DyadicBound n A x) (hy : DyadicBound n B y) (hn : 1 ≤ n) :
    DyadicBound n (A+B+1) (x+y) := by
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  have ha : A*n ≤ (A+B)*n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hb : B*n ≤ (A+B)*n := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  calc
    x+y ≤ (2:ℝ)^((A+B)*n) + 2^((A+B)*n) :=
      add_le_add (hx.2.trans (pow_le_pow_right₀ (by norm_num) ha))
        (hy.2.trans (pow_le_pow_right₀ (by norm_num) hb))
    _ = (2:ℝ)^((A+B)*n+1) := by rw [pow_succ,mul_two]
    _ ≤ _ := by rw [add_mul (A+B) 1 n,one_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms DyadicBound.constant
#print axioms DyadicBound.scale
#print axioms DyadicBound.mul
#print axioms DyadicBound.pow
#print axioms DyadicBound.add

end Cyclic.Orders.Joint.ArrayLift
end
