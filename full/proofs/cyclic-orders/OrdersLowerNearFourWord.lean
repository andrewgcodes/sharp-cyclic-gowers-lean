import OrdersLowerNearFourShort
import OrdersLowerNearFourConcentration

/-! Fourier separation for the shared observation theorem. A product
of positive single-letter kernels selects the required dual arc.
Its Fourier support is an iterated sumset of controlled length. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open WordProof
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

namespace WordProof

def repeats (a n : ℕ) := 2^(2*((a+3)*n)+n+3)
def exponent (a : ℕ) := 2*(a+3)+5

theorem decay_rate (a n : ℕ) (hn : 2 ≤ n) :
    (2:ℝ)^n + 4 ≤ (repeats a n:ℝ) * (eps ((a+3)*n)^2/4) := by
  have he (m : ℕ) : (((2^(2*m+n+3):ℕ):ℝ) * (eps m ^ 2 / 4)) = 2*(2:ℝ)^n := by
    rw [eps,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_add,show 2*m=m*2 by omega,pow_mul]
    field_simp
    ring
  have h : (4:ℝ) ≤ 2^n := (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) hn)
  rw [repeats,he]
  linarith

theorem word_rate (a n d : ℕ) (hn : 2 ≤ n) (hd : d ≤ 2^(2*n)) :
    repeats a n*d ≤ 2^(exponent a*n) := by
  refine (Nat.mul_le_mul_left _ hd).trans ?_
  rw [repeats,← pow_add,exponent]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

end WordProof

theorem fourier_word : FourierWord := by
  intro a _
  refine ⟨exponent a,by unfold exponent; omega,?_⟩
  intro n hn G _ _ hg S h₀ hneg y hy
  obtain ⟨T,ht,hcard,h⟩ := short_set hn hg S a
  have he := kernel_positive (R := repeats a n) (δ := eps ((a+3)*n))
    (by unfold eps; positivity) ((add_le_add_left hg 4).trans (decay_rate a n hn))
    y (T := T) (fun w hw => hy w (h w hw))
  apply Finset.nsmul_subset_nsmul_right h₀ (word_rate a n T.card hn hcard)
  by_contra hno
  exact he (support_kernel h₀ hneg ht _ y hno)

#print axioms WordProof.decay_rate
#print axioms WordProof.word_rate
#print axioms fourier_word
end Cyclic.Orders.NearFour
end
