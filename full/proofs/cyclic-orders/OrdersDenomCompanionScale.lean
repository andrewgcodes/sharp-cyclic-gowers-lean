import OrdersDefs
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Base-two scales for the bounded-coefficient and metric cube theorems.
The density index is independent of both the number and size of the labels. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset Sharp
open scoped Classical
set_option autoImplicit false

variable {k L C : ℕ} {K M B Q : ℝ} {V : Type} [AddCommGroup V]

/-- The iterated forward difference, with the sign of the last vertex positive. -/
def forwardAlt (f : Word k → V) :=
  ∑ w : Word k, ((-1:ℤ)^(k-w.card)) • f w

lemma forwardAlt_eq (f : Word k → V) : forwardAlt f = ((-1:ℤ)^k) • alt f := by
  rw [forwardAlt,alt,smul_sum]
  apply sum_congr rfl
  intro w _
  have hw : w.card ≤ k := by simpa only [Fintype.card_fin] using card_le_univ w
  have h : (-1:ℤ)^k = (-1:ℤ)^(k-w.card)*(-1:ℤ)^w.card := by
    rw [← pow_add,Nat.sub_add_cancel hw]
  rw [smul_smul,h,mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,mul_one]

lemma alt_of_forward {S : V → Prop} (hs : ∀ x, S x → S (-x)) {f : Word k → V}
    (h : S (forwardAlt f)) : S (alt f) := by
  rw [forwardAlt_eq] at h
  rcases neg_one_pow_eq_or ℤ k with he|he
  · simpa only [he,one_smul] using h
  simpa only [he,neg_one_smul,neg_neg] using hs _ h

private def bits (x : ℝ) := ⌈Real.logb 2 x⌉₊

private lemma bits_lower {x : ℝ} (hx : 0 < x) : x ≤ 2^bits x := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_ceil (Real.logb 2 x))
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hx,Real.rpow_natCast] at h

private lemma bits_upper {x : ℝ} (hx : 1 ≤ x) : (bits x:ℝ) ≤ Real.logb 2 (2*x) := by
  rw [Real.logb_mul (by norm_num) (by linarith : x ≠ 0),Real.logb_self_eq_one (by norm_num),
    add_comm]
  exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hx)).le

lemma int_abs (z : ℤ) : |(z:ℝ)| = (z.natAbs:ℝ) := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma natAbs_le {z : ℤ} (hz : |(z:ℝ)| ≤ B) (hb : B ≤ (2:ℝ)^L) : z.natAbs ≤ 2^L := by
  rw [int_abs] at hz
  exact_mod_cast hz.trans hb

lemma side_real {z : ℤ} (h : z.natAbs ≤ 2^(L^C)) (hL : (L:ℝ) ≤ Q) :
    |(z:ℝ)| ≤ (2:ℝ)^(Q^C) := by
  rw [int_abs]
  calc
    _ ≤ (2:ℝ)^(L^C) := by exact_mod_cast h
    _ = (2:ℝ)^((L:ℝ)^C) := by rw [← Nat.cast_pow,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hL _)

lemma scale (d : ℕ) (hk : 2 ≤ K) (hm : 1 ≤ M) (hb : 1 ≤ B) :
    ∃ n L : ℕ, 2 ≤ n ∧ n ≤ L ∧ d ≤ L ∧ eps n ≤ 1/K ∧
      (n:ℝ) ≤ Real.logb 2 (2*K) ∧ M ≤ (2:ℝ)^L ∧ B ≤ (2:ℝ)^L ∧
      (L:ℝ) ≤ 2+d+Real.logb 2 (2*B*M*K) ∧
      ∀ c C : ℕ, 2*c ≤ C → 1/K^C ≤ eps (c*n) := by
  have hk' : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  have hbm := one_le_mul_of_one_le_of_one_le hb hm
  have ht := one_le_mul_of_one_le_of_one_le hbm hk'
  have hkm := le_mul_of_one_le_left kp.le hbm
  have hmm : M ≤ B*M*K := (le_mul_of_one_le_left (by linarith) hb).trans
    (le_mul_of_one_le_right (by linarith) hk')
  have hbb : B ≤ B*M*K := (le_mul_of_one_le_right (by linarith) hm).trans
    (le_mul_of_one_le_right (by linarith) hk')
  let n := max 2 (bits K)
  let L := 2+d+bits (B*M*K)
  have h₁ : bits K ≤ bits (B*M*K) :=
    Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) kp hkm)
  have ht' : B*M*K ≤ (2:ℝ)^L := (bits_lower (by linarith : 0 < B*M*K)).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  have hK : K ≤ 2^n :=
    (bits_lower kp).trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  have hn : (n:ℝ) ≤ Real.logb 2 (2*K) := by
    rw [show n = max 2 (bits K) from rfl,Nat.cast_max,Nat.cast_ofNat]
    refine max_le ?_ (bits_upper hk')
    calc
      (2:ℝ) = Real.logb 2 ((2:ℝ)^2) := by
        rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  refine ⟨n,L,le_max_left _ _,by unfold n L; omega,by unfold L; omega,
    one_div_le_one_div_of_le kp hK,hn,hmm.trans ht',hbb.trans ht',?_,?_⟩
  · simp only [L,Nat.cast_add,Nat.cast_ofNat]
    rw [show 2*B*M*K = 2*(B*M*K) by ring]
    exact add_le_add le_rfl (bits_upper ht)
  intro c C hc
  have he : (2:ℝ)^n ≤ K^2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hn
    rw [Real.rpow_natCast,Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h
    exact h.trans (by nlinarith)
  apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(c*n))
  rw [Nat.mul_comm c,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) he c).trans
    ((pow_mul K 2 c).symm.le.trans (pow_le_pow_right₀ hk' hc))

#print axioms scale
#print axioms alt_of_forward
end Cyclic.Orders.Companion
end
