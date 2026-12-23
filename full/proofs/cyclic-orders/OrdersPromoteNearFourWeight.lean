import OrdersMomentsNearFourDistance
import OrdersPromoteNearFourFactors

/-! Stability of the empirical score and distance and of each
unnormalized selector weight. The sample size does not enter. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector.Stability
open Finset
open scoped Classical
set_option autoImplicit false
variable {I S : Type} [Fintype I] [Fintype S] [Nonempty S]
  {m : ℕ} {η R δ ε r : ℝ} {g g' : S → ℝ}

lemma score_change {u v : S → ℂ} (hg : ∀ l, |g l| ≤ 1) (hf : ∀ l, ‖v l‖ ≤ 1)
    (hu : ∀ l, ‖u l - v l‖ ≤ δ) (hc : ∀ l, |g l - g' l| ≤ ε) :
    |score g u - score g' v| ≤ δ+ε := by
  refine (abs_sub_le _ (score g v) _).trans
    (add_le_add ((score_lip hg u v).trans (distance_le hu)) ?_)
  rw [score,score,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun l _ => ?_)
  rw [← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans (hf l))).trans (hc l)

lemma distance_change {u v u' v' : S → ℂ}
    (hu : ∀ l, ‖u l - u' l‖ ≤ δ) (hv : ∀ l, ‖v l - v' l‖ ≤ δ) :
    |distance u v - distance u' v'| ≤ 2*δ := by
  have h₁ := distance_le hu
  have h₂ := distance_le hv
  have h₃ := distance_comm u u'
  have h₄ := distance_comm v v'
  rw [abs_sub_le_iff]
  constructor
  · linarith only [distance_triangle u u' v,distance_triangle u' v' v,h₁,h₂,h₄]
  linarith only [distance_triangle u' u v',distance_triangle u v v',h₁,h₂,h₃]

variable {W W' c c' : I → ℝ} {D D' : I → I → ℝ}

lemma loss_H (hi : Fintype.card I ≤ 2^m) (hr : 0 ≤ r) (hη : 0 < η)
    (hw : ∀ i, 0 ≤ W i) (hw' : ∀ i, 0 ≤ W' i)
    (hW : ∀ i, Loss r (τ m) (W i) (W' i)) (hd : ∀ i j, 0 ≤ D i j)
    (hD : ∀ i j, B m η * |D i j - D' i j| ≤ r) (i : I) :
    Loss (r+r) 0 (H m η W D i) (H m η W' D' i) := by
  apply Loss.sum_tail (add_nonneg hr hr) (tail_card hi)
  intro j
  exact (hW j).product (loss_kernel hη (hD i j)) hr hr (τ_pos m).le (hw j) (hw' j)
    (kernel_pos _ _ _).le (kernel_le_one _ hη (hd i j)) (kernel_pos _ _ _).le

lemma loss_weight (hi : Fintype.card I ≤ 2^m) (hr : 0 ≤ r) (hη : 0 < η)
    (hw : ∀ i, 0 ≤ W i) (hw' : ∀ i, 0 ≤ W' i)
    (hW : ∀ i, Loss r (τ m) (W i) (W' i)) (hW' : ∀ i, Loss r (τ m) (W' i) (W i))
    (hd' : ∀ i j, 0 ≤ D' i j) (hD : ∀ i j, B m η * |D' i j - D i j| ≤ r)
    (hc : ∀ i, A m η * |c i - c' i| ≤ r) (i : I) :
    Loss (r+r+(r+r)) (τ m) (weight m η W c D i) (weight m η W' c' D' i) := by
  have hN := (hW i).product (loss_gate hη (hc i)) hr hr (τ_pos m).le (hw i) (hw' i)
    (gate_pos _ _ _).le (gate_le_one _ hη _) (gate_pos _ _ _).le
  have hL := Loss.reciprocal (H_one m η hw D i) (H_one m η hw' D' i)
    (loss_H hi hr hη hw' hw hW' hd' hD i)
  rw [weight,weight,div_eq_mul_inv,div_eq_mul_inv]
  exact hN.product hL (add_nonneg hr hr) (add_nonneg hr hr) (τ_pos m).le
    (mul_nonneg (hw i) (gate_pos _ _ _).le) (mul_nonneg (hw' i) (gate_pos _ _ _).le)
    (inv_nonneg.mpr (H_pos _ _ hw _ _).le) (inv_le_one_of_one_le₀ (H_one _ _ hw _ _))
    (inv_nonneg.mpr (H_pos _ _ hw' _ _).le)

theorem weights_change {y y' : I → ℝ} {φ φ' : I → S → ℂ}
    (hi : Fintype.card I ≤ 2^m) (hη : 0 < η) (hu : η ≤ 1) (hR : 1 ≤ R)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hr : r = B m η * (2*(δ+ε)))
    (hy : ∀ i, |y i - y' i| ≤ δ)
    (hφ : ∀ i l, ‖φ i l - φ' i l‖ ≤ δ)
    (hc : ∀ i, |score g (φ i) - score g' (φ' i)| ≤ δ+ε) (i : I) :
    Loss (r+r+(r+r)) (τ m) (weights m η R y g φ i) (weights m η R y' g' φ' i) := by
  have hb := B_pos m hη
  have ht : 0 ≤ r := by rw [hr]; positivity
  have h₁ (j) : 20*((m:ℝ)+1)*|y j-y' j| ≤ r := by
    rw [hr]
    exact mul_le_mul (lipschitz_taper m hη hu) ((hy j).trans (by linarith)) (abs_nonneg _) hb.le
  apply loss_weight hi ht hη (fun _ => taper_nonneg _ _ _) (fun _ => taper_nonneg _ _ _)
    (fun j => loss_taper hR ht (h₁ j))
    (fun j => loss_taper hR ht (by rw [abs_sub_comm]; exact h₁ j))
    (fun _ _ => distance_nonneg _ _)
  · intro j l
    rw [hr,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      ((distance_change (hφ j) (hφ l)).trans (by linarith)) hb.le
  intro j
  rw [hr]
  exact mul_le_mul (lipschitz_gate m hη) ((hc j).trans (by linarith)) (abs_nonneg _) hb.le

#print axioms weights_change
#print axioms score_change
end Cyclic.Orders.NearFour.Selector.Stability
end
