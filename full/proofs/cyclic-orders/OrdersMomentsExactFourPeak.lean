import OrdersMomentsExactFourWeyl

/-! Count the joint skew image by Parseval. The only large quantity
is the number of frequencies in the common support box. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open Gowers
open scoped ComplexConjugate
namespace Skew
variable {p d r q L : ℕ} [NeZero p] {U : Fin d → ZMod p}
  {w : ZMod p → ℝ} {M : ZMod p → ZMod p}

lemma peak_energy (hw : Kernel U q L w) :
    (𝔼 x, w x ^ 2) ≤ (2:ℝ)^((L+2)*d) := by
  let f := fun x => (w x : ℂ)
  have he : (𝔼 x, w x ^ 2) = ∑ ξ, ‖hat f ξ‖^2 := by
    rw [parseval]
    simp only [f,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hbound (ξ) : ‖hat f ξ‖ ≤ 1 := by
    unfold hat
    refine (RCLike.norm_expect_le (K := ℂ)).trans (le_trans ?_ hw.mean.le)
    exact expect_le_expect fun x _ => by
      rw [norm_mul,Complex.norm_conj,norm_chi,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (hw.pos _)]
  let S := ProductKernel.points U (2^L)
  have hs (ξ) (hh : ξ ∉ S) : hat f ξ = 0 := by
    by_contra hn
    have hp : ProductKernel.support U (2^L) (-ξ) :=
      hw.support (-ξ) (by simpa only [chi_neg_left,hat,f] using hn)
    exact hh (by simpa only [neg_neg] using hp.neg.mem)
  rw [he,← sum_subset (subset_univ S) (fun ξ _ h => by rw [hs ξ h];simp)]
  calc
    _ ≤ ∑ _ ∈ S, (1:ℝ) := sum_le_sum fun ξ _ => pow_le_one₀ (norm_nonneg _) (hbound _)
    _ = S.card := by simp
    _ ≤ _ := by
      have hc := ProductKernel.card_points U (2^L)
      have hc' : S.card ≤ 2^((L+2)*d) := by
        rw [pow_mul,pow_add]
        exact hc.trans (Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := L);omega) _)
      exact_mod_cast hc'

lemma fourier_mass {s : ZMod p}
    (hw : Kernel U q L w) {β : ℝ} (hm : β ≤ 𝔼 t, mask U L M w s t)
    {a : ZMod p} (ha : ∀ t, hot U L M s t → ‖chi a (t-s) - 1‖ ≤ 1/2) :
    β/2 ≤ ‖hat (fun t => (mask U L M w s t:ℂ)) a‖ := by
  let z := fun t => (mask U L M w s t : ℂ)
  have h₁ (t) : mask U L M w s t / 2 ≤ (z t * conj (chi a t) * chi a s).re := by
    have he : z t * conj (chi a t) * chi a s = z t * conj (chi a (t-s)) := by
      rw [chi_sub,map_mul]
      simp [mul_assoc]
    rw [he,show z t = (mask U L M w s t : ℂ) from rfl,
      Complex.re_ofReal_mul,Complex.conj_re]
    by_cases h : hot U L M s t
    · have ht := (Complex.abs_re_le_norm _).trans (ha t h)
      rw [Complex.sub_re,Complex.one_re] at ht
      rw [mask,if_pos h,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp ht).1]) (hw.pos t).le
    · simp only [mask,if_neg h,zero_div,zero_mul,le_refl]
  have hh := expect_le_expect (s := univ) (fun t _ => h₁ t)
  rw [← expect_div,← Complex.re_expect,← expect_mul] at hh
  exact ((div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 2)).trans hh).trans
    ((Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_chi,mul_one];rfl))

lemma image_count (hw : Kernel U q L w) {s : ZMod p}
    {N : ℕ} (hm : eps N ≤ 𝔼 t, mask U L M w s t)
    (S : Finset (ZMod p)) (ha : ∀ a ∈ S, ∀ t, hot U L M s t → ‖chi a (t-s) - 1‖ ≤ 1/2) :
    S.card ≤ 2^((L+2)*d+2*(N+1)) := by
  let z := fun t => (mask U L M w s t:ℂ)
  have h : (S.card:ℝ) * (eps N/2)^2 ≤ (2:ℝ)^((L+2)*d) := by
    calc
      _ = ∑ _ ∈ S, (eps N/2)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, ‖hat z a‖^2 :=
        sum_le_sum fun a h => pow_le_pow_left₀ (by unfold eps; positivity)
          (fourier_mass hw hm (ha a h)) _
      _ ≤ ∑ a, ‖hat z a‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = 𝔼 t, ‖z t‖^2 := parseval _
      _ ≤ 𝔼 t, w t^2 := expect_le_expect fun t _ => by
        simp only [z,Complex.norm_real,Real.norm_eq_abs,sq_abs,mask]
        split <;> [exact le_rfl; exact (by simpa using sq_nonneg (w t))]
      _ ≤ _ := peak_energy hw
  have hc : (S.card:ℝ) ≤ 2^((L+2)*d+2*(N+1)) := by
    rw [pow_add,mul_comm 2 (N+1),pow_mul _ (N+1) 2,pow_succ _ N]
    rw [eps,div_div,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
    exact h
  exact_mod_cast hc

end Skew
#print axioms Skew.image_count
end Cyclic.Orders.NearFour.Exact
end
