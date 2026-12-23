import OrdersGowersNormalizeDefs
import ControlPeriodTransfer

/-! The readout costs polynomially many units in the logarithmic
parameter. A dyadic factor therefore pays for both of its norms. -/
noncomputable section
namespace Cyclic.Orders.Normalization
open Sharp (eps)
set_option autoImplicit false

lemma shrink (D n : ℕ) (hn : 2 ≤ n) :
    eps ((D+1)*n) * (1+(n:ℝ)^D) ≤ 1 := by
  have h₂ : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) (by omega)
  have hn' : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have he : (n:ℝ)^D ≤ 2^(D*n) := by
    rw [Nat.mul_comm D n,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hn' D
  rw [eps,one_div,inv_mul_le_iff₀ (by positivity),mul_one,add_mul,one_mul,pow_add]
  calc
    1+(n:ℝ)^D ≤ 2^(D*n) + 2^(D*n) :=
      add_le_add (one_le_pow₀ (by norm_num)) he
    _ ≤ 2^(D*n) * 2^n := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left h₂ (by positivity)

lemma scale (D A : ℕ) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    let C := 13^D + 13*A
    ∃ n : ℕ, 2 ≤ n ∧ eps n ≤ δ/2048 ∧
      (n:ℝ)^D ≤ C * Real.logb 2 (2/δ)^D ∧
      (δ/2)^C ≤ eps (A*n) := by
  intro C
  obtain ⟨ht,m,hm,hle,hd,hc⟩ := Control.Period.choose_scale hδ hu
  have hstep : eps (m+1) = 1/(2:ℝ)^m/2 := by rw [eps,pow_succ,div_div]
  refine ⟨m+1,by omega,by rw [hstep];linarith,?_,?_⟩
  · have hm' : ((m+1:ℕ):ℝ) ≤ 13*Real.logb 2 (2/δ) := by push_cast; linarith
    refine (pow_le_pow_left₀ (by positivity) hm' D).trans ?_
    rw [mul_pow]
    have ht' := zero_le_one.trans ht
    exact mul_le_mul_of_nonneg_right
      (show (13:ℝ)^D ≤ C by exact_mod_cast (Nat.le_add_right (13^D) (13*A)))
      (by positivity)
  have he : (δ/2)^13 ≤ eps (m+1) := by
    rw [hstep,show 13 = 12+1 from rfl,pow_succ]
    exact (mul_le_mul hc (show δ/2 ≤ 1/2 by linarith) (by positivity)
      (by positivity)).trans_eq (by ring)
  refine (pow_le_pow_of_le_one (by positivity : 0 ≤ δ/2) (by linarith)
    (show 13*A ≤ C from Nat.le_add_left _ _)).trans ?_
  rw [pow_mul,Nat.mul_comm A (m+1),eps_pow]
  exact pow_le_pow_left₀ (by positivity) he A

#print axioms shrink
#print axioms scale
end Cyclic.Orders.Normalization
end
