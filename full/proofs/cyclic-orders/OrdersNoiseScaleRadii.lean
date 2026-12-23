import OrdersNoiseBoundPoints
import OrdersWideContract
import OrdersNetworkNearFour

/-! Bound the physical radius without an alphabet
factor. Even the dimension of the error space can be as large
as an exponential in the bit scale. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}
open NearFour.Metric (Close)
variable {π : Vec r →+ G} {H : ℝ}
variable {A D b t : ℕ}


lemma noise_radius {h : ℕ} (hn : 1 ≤ n) (hr : r ≤ 2^(A*n)) (hw : R ≤ D*n)
    (ht : h ≤ 2^R) :
    (2:ℝ)*↑(2^n : ℕ)*↑(radius r (h*2^(A*n))+1) ≤ 2^((28+A+D+A)*n) := by
  have hu : h ≤ 2^(D*n) := ht.trans (Nat.pow_le_pow_right (by decide) hw)
  have hx : radius r (h*2^(A*n))+1 ≤ 2^25*2^(A*n)*(2^(D*n)*2^(A*n)) := by
    have hh : 1 ≤ 2^(A*n)*(2^(D*n)*2^(A*n)) := Nat.succ_le_of_lt (by positivity)
    calc _ ≤ radius (2^(A*n)) (2^(D*n)*2^(A*n))+1 := by unfold radius;gcongr
         _ ≤ _ := by
           unfold radius
           rw [mul_assoc 20000000,mul_assoc (2^25)]
           omega
  suffices 2*2^n*(radius r (h*2^(A*n))+1) ≤ 2^((28+A+D+A)*n) by exact_mod_cast this
  refine (Nat.mul_le_mul_left _ hx).trans ?_
  conv_lhs => lhs;lhs;change (2:ℕ)^1
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [add_mul]
  omega

lemma horizon (n m A : ℕ) :
    2^n*(2^n*(2^n*((2^n)^(2*m)*(2^n*2^(A*n))))) ≤ (2:ℕ)^(n*(2*m+4)+A*n) := by
  rw [← pow_mul]
  simp only [← pow_add]
  exact le_of_eq (congrArg (fun x : ℕ => 2^x) (by ring))

#print axioms noise_radius
#print axioms horizon

end Cyclic.Orders.Joint.Smoothed
end
