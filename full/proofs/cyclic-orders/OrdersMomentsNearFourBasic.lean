import OrdersMomentsNearFourDefs

/-! Positivity, kernel estimates and one-boundedness require no sampling
hypotheses. The normalization also covers the empty list. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {I S : Type} [Fintype I] [Fintype S] {η R : ℝ}

lemma A_pos (m : ℕ) (hη : 0 < η) : 0 < A m η := by unfold A; positivity

lemma B_pos (m : ℕ) (hη : 0 < η) : 0 < B m η := by unfold B; positivity

lemma ρ_pos (m : ℕ) (hη : 0 < η) : 0 < ρ m η := by unfold ρ; positivity

lemma τ_pos (m : ℕ) : 0 < τ m := Real.exp_pos _

lemma taper_nonneg (m : ℕ) (R y : ℝ) : 0 ≤ taper m R y := le_max_right _ _

lemma taper_le_one (m : ℕ) (hR : 0 < R) (y : ℝ) : taper m R y ≤ 1 := by
  have h₁ : 0 ≤ max (y-R) 0 / R := div_nonneg (le_max_right _ _) hR.le
  have h₂ : -(20:ℝ) * (m+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  exact max_le ((sub_le_self _ (τ_pos m).le).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h₂ h₁))) zero_le_one

lemma gate_pos (m : ℕ) (η c : ℝ) : 0 < gate m η c := Real.exp_pos _
lemma kernel_pos (m : ℕ) (η d : ℝ) : 0 < kernel m η d := Real.exp_pos _

lemma gate_le_one (m : ℕ) (hη : 0 < η) (c : ℝ) : gate m η c ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (A_pos m hη).le) (le_max_right _ _))

lemma gate_full (m : ℕ) {c : ℝ} (hc : η/3 ≤ c) : gate m η c = 1 := by
  rw [gate,max_eq_right (sub_nonpos.mpr hc),mul_zero,Real.exp_zero]

lemma kernel_le_one (m : ℕ) (hη : 0 < η) {d : ℝ} (hd : 0 ≤ d) : kernel m η d ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (B_pos m hη).le) hd)

lemma H_one (m : ℕ) (η : ℝ) {W : I → ℝ} (hW : ∀ i, 0 ≤ W i) (D : I → I → ℝ) (i : I) :
    1 ≤ H m η W D i :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (hW j) (kernel_pos _ _ _).le)

lemma H_pos (m : ℕ) (η : ℝ) {W : I → ℝ} (hW : ∀ i, 0 ≤ W i) (D : I → I → ℝ) (i : I) :
    0 < H m η W D i := zero_lt_one.trans_le (H_one _ _ hW D i)

lemma weight_nonneg (m : ℕ) (η : ℝ) {W : I → ℝ} (hW : ∀ i, 0 ≤ W i)
    (c : I → ℝ) (D : I → I → ℝ) (i : I) : 0 ≤ weight m η W c D i :=
  div_nonneg (mul_nonneg (hW _) (gate_pos _ _ _).le) (H_pos _ _ hW D i).le

lemma weights_nonneg (m : ℕ) (η R : ℝ) (y : I → ℝ) (g : S → ℝ) (φ : I → S → ℂ) (i : I) :
    0 ≤ weights m η R y g φ i :=
  weight_nonneg m η (fun j => taper_nonneg m R (y j)) _ _ _

lemma denominator_pos {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 < 1+∑ i, w i :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hw i)

lemma combine_bound {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {out : I → ℂ} (ho : ∀ i, ‖out i‖ ≤ 1) : |combine w out| ≤ 1 := by
  have hp := denominator_pos hw
  rw [combine,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_of_le_one_right (hw i) ((Complex.abs_re_le_norm _).trans (ho i))

theorem update_bound (m : ℕ) (η R : ℝ) (y : I → ℝ) (g : S → ℝ) (φ : I → S → ℂ)
    {out : I → ℂ} (ho : ∀ i, ‖out i‖ ≤ 1) : |update m η R y g φ out| ≤ 1 :=
  combine_bound (weights_nonneg _ _ _ _ _ _) ho

lemma distance_nonneg (φ ψ : S → ℂ) : 0 ≤ distance φ ψ := Real.sqrt_nonneg _

#print axioms update_bound
end Cyclic.Orders.NearFour.Selector
end
