import OrdersBracketNearFourPrefixDefs
import OrdersPartnersTransfer
import OrdersPeel
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Dyadic calibration for the size moment and the binary KL test. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace Kernel

namespace Prefix
variable {I Ω V : Type} [Fintype I] [Fintype Ω]
  {m N K j : ℕ} {p : Law I} {μ : Law Ω} {S D : Finset V} {P : I → V → Prop}
  {R : Ω → I → Prop} {ε δ : ℝ}

variable {b C : ℕ}

lemma decay (hε : ε < 1) (hb : (1-ε)^b ≤ eps (14*A+1)) (hn : 2 ≤ n)
    (hC : 14*A+1 ≤ C) :
    eps (C*n) + (1-ε)^(b*n) ≤ eps (14*A*n) := by
  have hl : 14*A*n + 1 ≤ (14*A+1)*n := by rw [add_mul,one_mul]; omega
  have h₁ := eps_le (hl.trans (Nat.mul_le_mul_right _ hC))
  have h₂ : (1-ε)^(b*n) ≤ eps (14*A*n+1) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hb n).trans
      ((eps_pow (14*A+1) n).ge.trans (eps_le hl))
  apply (add_le_add h₁ h₂).trans
  rw [eps,eps,pow_succ]
  exact le_of_eq (by ring)

lemma decay_batch (hε : ε < 1) (hb : (1-ε)^b ≤ eps (14*A+1)) (hn : 2 ≤ n)
    (hC : 14*A+1 ≤ C) (hm : b*n ≤ m) :
    (eps (C*n) + (1-ε)^(b*n))^m * ((((2:ℕ)^(A*n):ℕ):ℝ)^2)^(b*n) ≤
      eps (12*(A*m*n)) := by
  have hpos : 0 < 1-ε := by linarith
  have hbase : 1 ≤ ((((2:ℕ)^(A*n):ℕ):ℝ)^2) := by
    push_cast
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine (mul_le_mul (pow_le_pow_left₀
    (add_nonneg (eps_pos _).le (by positivity)) (decay hε hb hn hC) m)
    (pow_le_pow_right₀ hbase hm) (by positivity) (by have := eps_pos (14*A*n); positivity)).trans_eq ?_
  rw [← mul_pow,show 12*(A*m*n) = (12*A*n)*m by ring,eps_pow (12*A*n) m]
  congr 1
  push_cast
  rw [eps,eps,show 14*A*n = 12*A*n + A*n*2 by ring,pow_add,pow_mul (2:ℝ) (A*n)]
  field_simp

theorem kl_contradiction {q : ℕ} (hq : 1 ≤ q) (F μ : Law Ω) (hdom : F.dominated id μ)
    (hkl : F.KL μ ≤ (q:ℝ)) (E : Ω → Prop) (he : 1/2 ≤ F.probability E)
    (hb : μ.probability E ≤ eps (12*q)) : False := by
  have hlo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ht : 0 ≤ ((12*q:ℕ):ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [hlo])
  have hu : μ.probability E ≤ Real.exp (-(((12*q:ℕ):ℝ) * Real.log 2)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),← one_div]
    exact hb
  have h := (mul_le_mul_of_nonneg_left he ht).trans (KL_event (μ := F) (ν := μ) hdom E hu)
  push_cast at h
  linarith only [h,hkl,hq',mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg q)]

#print axioms decay_batch
#print axioms kl_contradiction
end Prefix
end Kernel
end Cyclic.Orders.NearFour
end
