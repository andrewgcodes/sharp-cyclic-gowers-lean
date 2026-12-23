import OrdersFibreNearFourChannelDefs
import Mathlib.Algebra.Order.BigOperators.Expect

/-! A maximal atom of the smoothed law suffices for the converse.
First bound the fourth power by the second times the trivial maximum,
then expand the second into the pair correlations of interest. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
namespace Channel
open Fourier
variable {G : Type} [Fintype G] [AddCommGroup G]
  {S : Finset (Fourier.Char G)} {n m : ℕ}

lemma conv_mass (N P : Law G) (z : G) :
    (N.conv P).mass z = P.avg (fun w => N.mass (z-w)) := by
  rw [Law.conv_comm]
  have hh := (P.conv N).avg_ite (fun a => a) z
  rw [Law.map_id,Law.avg_conv] at hh
  rw [← hh]
  apply Law.avg_congr
  intro w _
  have he := N.avg_ite (fun a => a) (z-w)
  rw [Law.map_id] at he
  rw [← he]
  apply Law.avg_congr
  intro x _
  simp only [show w+x=z ↔ x=z-w by rw [add_comm,eq_sub_iff_add_eq]]

def moment (P : Law G) (a : Fourier.Char G) : ℂ :=
  ∑ w, (P.mass w:ℂ) * a w

lemma term_bound (P : Law G) (z : G) (a : Fourier.Char G) :
    P.avg (fun w => (a (z-w)).re) ≤ ‖moment P a‖ := by
  have he : P.avg (fun w => (a (z-w)).re) =
      (a z * conj (moment P a)).re := by
    unfold moment Law.avg
    rw [map_sum,mul_sum,Complex.re_sum]
    refine sum_congr rfl fun w _ => ?_
    dsimp only
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,map_mul,
      Complex.conj_ofReal,mul_left_comm,Complex.re_ofReal_mul]
  rw [he]
  apply (Complex.re_le_norm _).trans
  simp

lemma power_expand (S : Finset (Fourier.Char G)) (z : G) :
    power S z = ∑ a ∈ S, ∑ b ∈ S, ((a-b) z).re := by
  have he : (power S z:ℂ) = ∑ a ∈ S, ∑ b ∈ S, (a-b) z := by
    rw [power,norm_square,signal,map_sum,sum_mul]
    simp only [mul_sum,AddChar.sub_apply,AddChar.map_neg_eq_conj]
  simpa only [Complex.ofReal_re,Complex.re_sum] using congrArg Complex.re he

lemma first_moment (S : Finset (Fourier.Char G)) (P : Law G) (z : G) :
    P.avg (fun w => power S (z-w)) ≤ ∑ a ∈ S, ∑ b ∈ S, ‖moment P (a-b)‖ := by
  simp only [Law.avg,power_expand,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun b _ => term_bound P z (a-b)

lemma max_mass (P : Law G) {A : ℝ} (ha : 0 < A) (h : P.H ≤ Real.log A) :
    ∃ z, 1/A ≤ P.mass z := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ P.mass univ_nonempty
  have hp : 0 < P.mass z := by
    by_contra! h₀
    have hh := sum_nonpos (s := univ) fun x hx => (hz x hx).trans h₀
    rw [P.total] at hh
    norm_num at hh
  refine ⟨z,?_⟩
  apply (Real.log_le_log_iff (by positivity) hp).mp
  rw [one_div, Real.log_inv]
  linarith only [(P.H_lower (fun x => hz x (mem_univ _))).trans h]

lemma large_atom (hS : S.Nonempty) (K : ℝ) (hk : 0 < K)
    (hd : ((S+S).card:ℝ) ≤ K*S.card) (P : Law G)
    (h : (weight S hS).cost P ≤ m) :
    ∃ z : G, 1/(K*(Fintype.card G:ℝ)/S.card * (2:ℝ)^(2*m)) ≤
      ((weight S hS).conv P).mass z := by
  have hs := count_pos S hS
  apply max_mass _ (by positivity)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hh : (1:ℝ) ≤ 2*Real.log 2 := Fourier.log_two le_rfl
  push_cast
  unfold Law.cost at h
  linarith only [h,H_top S hS K hk hd,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]

lemma average_large (hS : S.Nonempty) (K : ℝ) (hk : 0 < K)
    (hd : ((S+S).card:ℝ) ≤ K*S.card) (P : Law G)
    (h : (weight S hS).cost P ≤ m) :
    1/(K^2 * (2:ℝ)^(2*m)) ≤ 𝔼 a ∈ S, 𝔼 b ∈ S, ‖moment P (a-b)‖ := by
  obtain ⟨z,hz⟩ := large_atom hS K hk hd P h
  have hs := count_pos S hS
  let D := (Fintype.card G:ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hc (x : G) : (weight S hS).mass x ≤ K/(D*S.card) * power S x := by
    apply (weight_compare S hS K hd x).trans
    rw [sq (power S x),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (power_nonneg S x)
    apply (mul_le_mul_of_nonneg_left (power_bound S x) (by positivity : 0 ≤ K/(D*S.card^3))).trans
    exact le_of_eq (by field_simp)
  rw [conv_mass] at hz
  have h₁ := hz.trans (P.avg_mono (fun w _ => hc (z-w)))
  rw [Law.avg_smul] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (first_moment S P z) (by positivity))
  simp only [Finset.expect_eq_sum_div_card,← sum_div]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < K*(S.card:ℝ)/D)
  convert h₂ using 1
  · change _ = 1/(K*D/S.card*2^(2*m))
    field_simp
  · field_simp

lemma square_mean {I : Type} {T : Finset I} (ht : T.Nonempty) (F : I → ℝ) :
    (𝔼 x ∈ T, F x)^2 ≤ 𝔼 x ∈ T, (F x)^2 := by
  simpa only [mul_one,one_pow,Finset.expect_const ht] using
    expect_mul_sq_le_sq_mul_sq T F (fun _ => 1)

lemma converse (hS : S.Nonempty) (hd : ((S+S).card:ℝ) ≤ (2:ℝ)^n*S.card) (P : Law G)
    (h : (weight S hS).cost P ≤ m) :
    eps (4*(n+m)) ≤ 𝔼 x ∈ S, 𝔼 y ∈ S, ‖moment P (x-y)‖^2 := by
  have hh := average_large hS _ (by positivity) hd P h
  have he : eps (4*(n+m)) = (1/(((2:ℝ)^n)^2 * 2^(2*m)))^2 := by
    rw [Sharp.eps,div_pow,one_pow,← pow_mul,← pow_add,← pow_mul]
    congr 2; ring
  rw [he]
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  apply (square_mean hS (fun a => 𝔼 b ∈ S, ‖moment P (a-b)‖)).trans
  exact expect_le_expect fun a _ => square_mean hS (fun b => ‖moment P (a-b)‖)

#print axioms converse
end Channel
end Cyclic.Orders.NearFour
end
