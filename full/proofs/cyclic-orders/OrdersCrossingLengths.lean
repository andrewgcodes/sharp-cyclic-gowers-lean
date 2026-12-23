import OrdersCrossingSeparation

/-! The filtering length depends only on the initial
correlation. The larger sampling length may also use the
bit bound for the public pairs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p M J : ℕ}


def filterLength (m : ℕ) : ℕ := 2^(64*m+27)

def sampleLength (m J : ℕ) : ℕ := 2^(64*m+32+J)

lemma dyadic_drop (m : ℕ) : eps (m*2+3) = eps m ^ 2 / 8 := by
  rw [← eps_pow]
  unfold eps
  rw [pow_add]
  norm_num [div_mul_eq_div_div]

lemma dyadic_cancel (a b : ℕ) : (2:ℝ)^(a*2+b) * eps a ^ 2 = 2^b := by
  rw [← eps_pow,eps,pow_add]
  field_simp

theorem dyadic_tuning (m : ℕ) (hm : M ≤ 2^J) (hp : sampleLength m J ≤ p) :
    Tuning p M (filterLength m) (sampleLength m J) (powerSize (16*m+5) J)
      (eps m ^ 8 / 2) (eps (16*m+5)) (eps (32*m+13)) := by
  have ha : eps m ^ 8 / 2 = eps (8*m+1) := by
    rw [← eps_pow,Nat.mul_comm m 8,eps,eps,pow_succ,div_mul_eq_div_div]
  have hd : eps (16*m+5) = eps (8*m+1)^2 / 8 := by
    rw [show 16*m+5=(8*m+1)*2+3 by omega,dyadic_drop]
  have he : eps (32*m+13) = eps (16*m+5)^2 / 8 := by
    rw [show 32*m+13=(16*m+5)*2+3 by omega,dyadic_drop]
  rw [ha]
  refine ⟨(eps_pos _).le,(eps_pos _).le,eps_pos _,?_,?_,power_separates _ hm,?_,hp,?_,?_⟩
  · linarith only [hd,eps_le (show 16*m+5 ≤ 32*m+13 by omega)]
  · linarith only [he]
  · exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64*m+27 ≤ 64*m+32+J by omega)) hp
  · rw [filterLength,Nat.cast_pow,Nat.cast_ofNat,
      show 64*m+27=(32*m+13)*2+1 by omega,dyadic_cancel,pow_one]
  · rw [sampleLength,Nat.cast_pow,Nat.cast_ofNat,
      show 64*m+32+J=(32*m+13)*2+(6+J) by omega,dyadic_cancel,pow_add]
    norm_num
    exact_mod_cast hm

#print axioms dyadic_drop
#print axioms dyadic_cancel
#print axioms dyadic_tuning

end Cyclic.Orders.Joint.Crossing
end
