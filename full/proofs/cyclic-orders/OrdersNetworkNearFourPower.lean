import OrdersNetworkNearFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

@[simp] lemma conv_zero (P : Law G) : P.conv (Law.pure 0) = P := by
  apply Law.avg_ext
  intro f
  simp

@[simp] lemma zero_conv (P : Law G) : (Law.pure 0).conv P = P := by
  rw [Law.conv_comm,conv_zero]

lemma conv_cross (P Q R S : Law G) :
    (P.conv Q).conv (R.conv S) = (P.conv R).conv (Q.conv S) := by
  rw [Law.conv_assoc,← Law.conv_assoc Q,Law.conv_comm Q R,
    Law.conv_assoc R,Law.conv_assoc]

@[simp] lemma convPow_zero (Z : Law G) : convPow Z 0 = Law.pure 0 := rfl
lemma convPow_succ (Z : Law G) (m : ℕ) : convPow Z (m+1) = (convPow Z m).conv Z := rfl
@[simp] lemma convPow_one (Z : Law G) : convPow Z 1 = Z := zero_conv Z

lemma convPow_add (Z : Law G) (m n : ℕ) :
    convPow Z (m+n) = (convPow Z m).conv (convPow Z n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,convPow_succ,ih,Law.conv_assoc,convPow_succ Z n]

lemma convPow_conv (P Q : Law G) (n : ℕ) :
    convPow (P.conv Q) n = (convPow P n).conv (convPow Q n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [convPow_succ,ih,conv_cross,convPow_succ,convPow_succ]

lemma convPow_mul (Z : Law G) (m n : ℕ) :
    convPow Z (m*n) = convPow (convPow Z m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,convPow_add,ih,convPow_succ]

lemma convPow_cost (Z : Law G) (m : ℕ) :
    (convPow Z m).cost Z * ((m:ℝ)+1) ≤ (convPow Z (m+1)).H := by
  induction m with
  | zero => simpa only [Nat.cast_zero,zero_add,mul_one,Law.cost,← convPow_succ] using
      sub_le_self (convPow Z 1).H (convPow Z 0).H_nonneg
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_right (Law.diminish (convPow Z m) Z Z)
      (by positivity : 0 ≤ (m:ℝ)+1)
    rw [← convPow_succ] at h
    have he : (convPow Z (m+1)).cost Z =
        (convPow Z (m+1+1)).H - (convPow Z (m+1)).H := rfl
    rw [Nat.cast_succ,mul_add _ _ 1,mul_one]
    linarith only [ih,h,he]

lemma convPow_diminish (P Q : Law G) {m : ℕ} (hm : 1 ≤ m) :
    (convPow P m).cost Q ≤ P.cost Q := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [convPow_add,convPow_one]
  exact Law.diminish _ _ _

#print axioms convPow_cost

end Cyclic.Orders.NearFour
end
