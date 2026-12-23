import OrdersMomentsExactFourTranspose
import OrdersCoefficientsExactFourOffset

/-! Compare the original frequency row to its transposed character.
The integer part of the coefficient can have arbitrary height. Only
its phase and the fractional rounding error enter the estimate. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Initial
open Finset Gowers Skew
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r d n : ℕ} [NeZero p] {δ : ℝ}

def rem (x : ℝ) (t : ZMod p) := x * center t - (carry (round x) t:ℝ)

lemma rem_le {t : ZMod p} {x : ℝ} (ht : |center t| ≤ δ)
    (hx : |center ((round x:ZMod p)*t)| ≤ δ) : |rem x t| ≤ 2*δ := by
  have he : rem x t = (x-round x)*center t + center ((round x:ZMod p)*t) := by
    rw [rem,Integration.center_product]
    ring
  rw [he,two_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hx
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round x).trans (by norm_num))).trans ht

omit [NeZero p] in
lemma expansion (c : ℝ) (b : Fin r → ℝ) (m : Fin r → ℤ) (A : Fin r → ZMod p)
    (x t : ZMod p) :
    (c + ∑ i, b i * (center (A i*x) + m i)) * center t -
        ((∑ i, (carry (round (b i)) t:ℝ) * center (A i*x)) +
          ((carry (round c) t + ∑ i, carry (round (b i)) t * m i:ℤ):ℝ)) =
      rem c t + ∑ i, rem (b i) t * (center (A i*x) + m i) := by
  simp only [rem,Int.cast_add,Int.cast_sum,Int.cast_mul,add_mul,sum_mul]
  have he (i) : (b i * (center (A i*x) + m i)) * center t =
      (b i * center t - (carry (round (b i)) t:ℝ)) * (center (A i*x)+m i) +
      (carry (round (b i)) t:ℝ)*center (A i*x) + (carry (round (b i)) t:ℝ)*m i := by ring
  simp only [he,sum_add_distrib]
  ring

omit [NeZero p] in
lemma entry_bound {m : ℤ} (hm : m.natAbs ≤ 2^n) (x : ZMod p) :
    |center x + m| ≤ 2*(2:ℝ)^n := by
  have ht : |(m:ℝ)| ≤ 2^n := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hm
  have h := one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2)
  exact (abs_add_le _ _).trans (by linarith only [h,ht,center_bound x])

lemma phase {U : Fin d → ZMod p} {A : Fin r → ZMod p} {b : Fin r → ℝ}
    {c : ℝ} {m : Fin r → ℤ} {ξ x t : ZMod p}
    (he : (ξ.val:ℝ) = c + ∑ i, b i * (center (A i*x) + m i))
    (hm : ∀ i, (m i).natAbs ≤ 2^n) (hr : r ≤ 2^(2*n))
    (hu : Contains U A (fun i => round (b i))) (hc : (round c:ZMod p) ∈ Set.range U)
    (ht : Bohr U δ t) :
    ‖chi (-ξ) t - chi (-(left A (fun i => round (b i)) t)) x‖ ≤
      (2:ℝ)^(3*n+6)*δ := by
  have hξ : chi ξ t = e ((ξ.val:ℝ)*center t) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (Integration.e_int_center (ξ.val:ℤ) t).symm
  have h₀ := (hu.short ht).1
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h₀
  have h₁ : |rem c t| ≤ 2*δ := rem_le h₀ (by obtain ⟨i,hi⟩ := hc; rw [← hi]; exact ht i)
  have h₂ (i) : |rem (b i) t * (center (A i*x)+m i)| ≤ 2*δ*(2*2^n) := by
    rw [abs_mul]
    exact mul_le_mul (rem_le h₀ ((hu.short ht).2.2.1 i)) (entry_bound (hm i) _)
      (abs_nonneg _) (by positivity)
  let z := carry (round c) t + ∑ i, carry (round (b i)) t * m i
  rw [chi_neg_left,chi_neg_left,← map_sub,Complex.norm_conj,hξ,he,left,
    ← Integration.e_combo,← e_int (∑ i, (carry (round (b i)) t:ℝ) * center (A i*x)) z]
  apply (phase_lip _ _).trans
  unfold z
  rw [expansion]
  have h₃ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => h₂ i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₃
  have h₄ : (r:ℝ) ≤ 2^(2*n) := by exact_mod_cast hr
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_right h₄ (by positivity))
  have h₆ := (abs_add_le _ _).trans (add_le_add h₁ h₅)
  apply (mul_le_mul_of_nonneg_left h₆ (by norm_num : (0:ℝ) ≤ 8)).trans
  rw [show 3*n+6 = (2*n+n)+6 by omega,pow_add,pow_add]
  have h₇ : δ ≤ 2^(2*n) * 2^n * δ :=
    le_mul_of_one_le_left hδ (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
  linarith only [h₇,hδ]

#print axioms phase
end Cyclic.Orders.NearFour.Exact.Initial
end
