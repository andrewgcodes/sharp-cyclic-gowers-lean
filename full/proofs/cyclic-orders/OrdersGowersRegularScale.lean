import OrdersGowersRegularNet

/-! The index for the Haar theorem measures a cube integral, whereas
the prime input measures a norm. The resulting increase in the dyadic
index is linear at every fixed order. -/
noncomputable section
namespace Cyclic.Orders.Nil.Regular
open Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s p d D n : ℕ} {δ η ε : ℝ}


def index (s n : ℕ) := (n+2)*2^s

lemma index_ge (s n : ℕ) : 2 ≤ index s n :=
  (show 2 ≤ n+2 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma index_eq (s n : ℕ) : eps (index s n) = (eps n/4)^(2^s) := by
  have he : eps (n+2) = eps n / 4 := by
    rw [eps,eps,pow_add,div_div]; norm_num
  rw [← he,index,eps,eps,pow_mul,div_pow,one_pow]

lemma scale (s A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      A * (index s n)^A ≤ C*n^C ∧ eps (C*n) ≤ eps (A * index s n)/8 := by
  let b := 2 * 2^s
  let C := A*b^A + (A*b+3) + A
  have hAC : A ≤ C := by unfold C; omega
  refine ⟨C,hA.trans hAC,?_⟩
  intro n hn
  have hi : index s n ≤ b * n := by
    unfold index b
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · calc
      _ ≤ A*(b*n)^A := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
      _ = (A*b^A)*n^A := by rw [mul_pow,mul_assoc]
      _ ≤ C*n^C := Nat.mul_le_mul (by unfold C; omega)
        (Nat.pow_le_pow_right (by omega) hAC)
  · have ht : A * index s n + 3 ≤ C * n := by
      calc
        _ ≤ A*(b*n) + 3*n := Nat.add_le_add (Nat.mul_le_mul_left A hi) (by omega)
        _ = (A*b+3)*n := by rw [add_mul,mul_assoc A b n]
        _ ≤ C*n := Nat.mul_le_mul_right _ (by unfold C; omega)
    have he : eps (A*index s n)/8 = eps (A*index s n+3) := by
      rw [eps,eps,pow_add,div_div]; norm_num
    rw [he]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ht)

lemma available_of_haar (hs : 2 ≤ s)
    (h : HaarAt (s-1) (index s n) D η) (A : Stage s) : Available A D (eps n) η := by
  intro g hg ht
  apply h A.G A.step g (A.unit g hg)
  rw [show s-1+1 = s by omega,index_eq]
  exact ht

#print axioms scale
#print axioms available_of_haar

end Cyclic.Orders.Nil.Regular
end
