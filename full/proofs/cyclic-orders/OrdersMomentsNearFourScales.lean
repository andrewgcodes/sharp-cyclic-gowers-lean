import OrdersMomentsNearFourBasic

/-! At most 2^m candidates are charged in either exponential tail.
No estimate uses a lower bound on the number of candidates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {m : ℕ} {η c d : ℝ}

lemma exp_one_two : (2:ℝ) ≤ Real.exp 1 := by
  linarith only [Real.add_one_le_exp (1:ℝ)]

lemma exp_tail (m : ℕ) : (2:ℝ)^m * Real.exp (-(m:ℝ)) ≤ 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  have he : Real.exp m = (Real.exp 1)^m := by
    simp
  rw [he]
  exact pow_le_pow_left₀ (by norm_num) exp_one_two _

lemma taper_core {R y : ℝ} (hy : y ≤ R) (m : ℕ) : 1/2 ≤ taper m R y := by
  have ht : τ m ≤ 1/2 := by
    have he : τ m ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))])
    rw [Real.exp_neg] at he
    exact he.trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) exp_one_two)
  rw [taper,max_eq_right (sub_nonpos.mpr hy),zero_div,mul_zero,Real.exp_zero]
  exact le_max_of_le_left (by linarith)

lemma rho_length (m : ℕ) (η : ℝ) : (q m : ℝ) * ρ m η = η/100 := by
  unfold q ρ
  push_cast
  field_simp

lemma kernel_radius (m : ℕ) (hη : 0 < η) : B m η * ρ m η = 10*((m:ℝ)+1) := by
  unfold B ρ
  field_simp
  ring

lemma kernel_far (m : ℕ) (hη : 0 < η) (hd : ρ m η ≤ d) :
    kernel m η d ≤ Real.exp (-(m:ℝ)) := by
  have hh := (kernel_radius m hη).ge.trans (mul_le_mul_of_nonneg_left hd (B_pos m hη).le)
  apply Real.exp_le_exp.mpr
  rw [neg_mul]
  linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

lemma kernel_near (m : ℕ) (hη : 0 < η) (hd : d ≤ 1/B m η) :
    Real.exp (-1) ≤ kernel m η d := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_le_neg_iff,mul_comm]
  exact (le_div_iff₀ (B_pos m hη)).mp hd

lemma gate_low (m : ℕ) (hη : 0 < η) (hc : c ≤ η/4) :
    gate m η c ≤ Real.exp (-(m:ℝ)) := by
  have h₁ : η/12 ≤ max (η/3-c) 0 := le_max_of_le_left (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (A_pos m hη).le
  have h₃ : A m η * (η/12) = 200*((m:ℝ)+1)/12 := by
    unfold A
    field_simp
  apply Real.exp_le_exp.mpr
  rw [neg_mul]
  linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

variable {I : Type} [Fintype I]

lemma charge_tail (hm : Fintype.card I ≤ 2^m) (s : Finset I) (g : I → ℝ)
    (hg : ∀ i ∈ s, g i ≤ Real.exp (-(m:ℝ))) : ∑ i ∈ s, g i ≤ 1 := by
  have hs : (s.card:ℝ) ≤ 2^m := by exact_mod_cast (card_le_univ s).trans hm
  refine (sum_le_sum hg).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans (exp_tail m)

#print axioms kernel_far
#print axioms gate_low
end Cyclic.Orders.NearFour.Selector
end
