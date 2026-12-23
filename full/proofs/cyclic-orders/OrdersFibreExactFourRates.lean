import OrdersFibreExactFourRegular

/-! Explicit choices at every scale. The concentration radius is smaller
than required in order to control an entire box of test frequencies. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}
namespace ProductKernel
variable [NeZero p] {U : Fin d → ZMod p} {m n b : ℕ}

def exponent (n : ℕ) := 2^(20*n)
def kernel (U : Fin d → ZMod p) (n : ℕ) := density U (exponent n)

lemma eps_antitone {j k : ℕ} (h : j ≤ k) : eps k ≤ eps j :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma shift_bits (a b : ℕ) : (2:ℝ)^a * eps (a+b) = eps b := by
  rw [eps,eps,pow_add]; field_simp

lemma amp_bound (hn : 2 ≤ n) (hd : d ≤ 2^n) :
    (exponent n:ℝ)*2*d*8 ≤ (2:ℝ)^(23*n) := by
  have ht : exponent n*2*d*8 ≤ 2^(23*n) := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)).trans
    rw [exponent,← pow_succ,← pow_add,show 8 = (2:ℕ)^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast ht

lemma side_bound (hn : 2 ≤ n) (hd : d ≤ 2^n) : exponent n*2*d ≤ 2^(25*n) := by
  have hh : exponent n*2*d*8 ≤ 2^(23*n) := by exact_mod_cast amp_bound hn hd
  exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 8)).trans (hh.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

lemma base_bound (hn : 2 ≤ n) (hd : d ≤ 2^n) :
    2*(exponent n:ℝ)*d+1 ≤ (2:ℝ)^(22*n) := by
  have h : 2*exponent n*d+1 ≤ 2^(22*n) := by
    have he : 2*exponent n*d ≤ 2^(20*n+1+n) := by
      rw [exponent,Nat.mul_comm 2,← pow_succ,pow_add _ _ n]
      exact Nat.mul_le_mul_left _ hd
    apply (Nat.add_le_add he (Nat.one_le_two_pow (n := 20*n+1+n))).trans
    rw [← Nat.mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

lemma growth (hn : 2 ≤ n) (hd : d ≤ 2^n) :
    (22*n)*d + 5*n ≤ 2^(10*n) := by
  have h : 27 ≤ 2^(3*n) := (by decide : 27 ≤ 2^6).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 27*n*2^n := by
      have h₁ := Nat.mul_le_mul_left (22*n) hd
      have h₂ := Nat.le_mul_of_pos_right (5*n) (by positivity : 0 < 2^n)
      nlinarith
    _ ≤ 2^(3*n)*2^n*2^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul h Nat.lt_two_pow_self.le)
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma decay (hn : 2 ≤ n) (hd : d ≤ 2^n) :
    Real.exp (-((exponent n:ℝ) * eps (5*n)^2)) * (2*(exponent n:ℝ)*d+1)^d ≤ eps (5*n) := by
  have he : (exponent n:ℝ) * eps (5*n)^2 = (2:ℝ)^(10*n) := by
    rw [exponent,Nat.cast_pow,Nat.cast_ofNat,eps,div_pow,one_pow,← pow_mul,
      show 5*n*2=10*n by ring,show 20*n=10*n+10*n by ring,pow_add]
    field_simp
  rw [he,Real.exp_neg,inv_mul_eq_div,eps,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (base_bound hn hd) d)
    (by positivity : (0:ℝ) ≤ 2^(5*n))).trans
  rw [← pow_mul,← pow_add]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow]
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (by exact_mod_cast growth hn hd)

lemma kernel_off (hn : 2 ≤ n) (hd : d ≤ 2^n) (x : ZMod p) (hx : ¬Bohr U (eps (5*n)) x) :
    kernel U n x ≤ eps (5*n) := by
  have hp : 0 ≤ eps (5*n) := by unfold eps; positivity
  rw [kernel,density,div_le_iff₀ (mass_pos _ _)]
  refine (raw_off _ hp hx).trans ?_
  let C := (2*(exponent n:ℝ)*d+1)^d
  calc
    _ ≤ Real.exp (-((exponent n:ℝ) * eps (5*n)^2)) * (C * mass U (exponent n)) :=
      le_mul_of_one_le_right (Real.exp_pos _).le (mass_lower _ _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (decay hn hd) (mass_pos _ _).le

lemma log_control (hn : 2 ≤ n) (hd : d ≤ 2^n) {r : ℝ} (hr : 0 ≤ r)
    (x y : ZMod p) (hy : Bohr U r y) :
    |Real.log (kernel U n (x+y)) - Real.log (kernel U n x)| ≤ 2^(23*n) * r :=
  (density_log _ hy _).trans (mul_le_mul_of_nonneg_right (amp_bound hn hd) hr)

lemma ratio (hn : 2 ≤ n) (hd : d ≤ 2^n) (x y : ZMod p) (hy : Bohr U (eps (25*n)) y) :
    |kernel U n (x+y) - kernel U n x| ≤ eps n * kernel U n x := by
  have hh := log_control hn hd (by unfold eps; positivity) x y hy
  rw [show 25*n = 23*n+2*n by omega,shift_bits] at hh
  have hs := hh.trans (eps_antitone (show n+1 ≤ 2*n by omega))
  have hl := hs.trans (eps_antitone (Nat.zero_le _))
  rw [show eps 0 = 1 by norm_num [eps]] at hl
  have he := (Real.abs_exp_sub_one_le hl).trans (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0:ℝ) ≤ 2))
  have h₁ : 0 < kernel U n (x+y) := density_pos _ _ _
  have h₂ : 0 < kernel U n x := density_pos _ _ _
  rw [Real.exp_sub,Real.exp_log h₁,Real.exp_log h₂,div_sub_one h₂.ne',abs_div,abs_of_pos h₂,
    show 2*eps (n+1) = eps n by rw [eps,eps,pow_succ];field_simp] at he
  exact (div_le_iff₀ h₂).mp he

#print axioms kernel_off
#print axioms ratio
end ProductKernel
end Cyclic.Orders.NearFour.Exact
end
