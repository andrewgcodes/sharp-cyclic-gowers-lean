import OrdersShortExactFourTransfer

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace FlagBasis

lemma distortion_dyadic {d q : ℕ} (hd : d ≤ 2^q) :
    distortion d q ≤ (2:ℝ)^((q+3)*(2+4*q)) := by
  have hscale : scale d ≤ (2:ℝ)^(q+3) := by
    have h : (d:ℝ) ≤ 2^q := by exact_mod_cast hd
    have h₀ : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
    rw [pow_add]
    unfold scale
    linarith
  have hm : (d:ℝ)+1 ≤ (2:ℝ)^(q+3) := by
    apply le_trans _ hscale
    unfold scale; linarith [Nat.cast_nonneg (α := ℝ) d]
  calc
    _ ≤ ((2:ℝ)^(q+3))^2 * ((((2:ℝ)^(q+3))^q)^2 * (((2:ℝ)^(q+3))^2)^q) := by
      unfold distortion loss
      have := scale_one d
      gcongr
    _ = _ := by
      rw [pow_mul]
      generalize (2:ℝ)^(q+3) = z
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      congr 1
      omega

lemma rate (A t : ℕ) (ht : 2 ≤ t) :
    (A+16*t+3)*(2+4*(A+16*t)) ≤ (A+19)*(4*A+66)*t^8 := by
  have h : 2 ≤ t^2 := by nlinarith
  calc
    _ ≤ ((A+19)*t)*((4*A+66)*t) := by
      apply Nat.mul_le_mul <;> nlinarith
    _ = (A+19)*(4*A+66)*t^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

end FlagBasis

open FlagBasis in
theorem seysen : Seysen := by
  intro A _
  refine ⟨(A+19)*(4*A+66),Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro t ht E h h' h'' r hr Λ hfin hdim
  have hq : r ≤ 2^(A+16*t) := hr.trans (by
    rw [pow_add,mul_comm 16,pow_mul]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  obtain ⟨b,c,hb,hc,he,hp,hv,hδ⟩ := from_space (Λ := Λ) hfin hdim hq
  refine ⟨b,c,hb,hc,he,hp,?_,hδ⟩
  intro i x
  exact (hv i x).trans (mul_le_mul_of_nonneg_right ((distortion_dyadic hq).trans
    (pow_le_pow_right₀ (by norm_num) (rate A t ht))) (norm_nonneg x))

#print axioms FlagBasis.distortion_dyadic
#print axioms seysen

end Cyclic.Orders.NearFour.Exact
end
