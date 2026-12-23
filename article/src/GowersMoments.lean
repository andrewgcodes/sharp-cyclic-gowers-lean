import GowersAverage

/-! Pointwise mean-square estimates for positive subprobability averages. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

variable {ι : Type} [Fintype ι] [Fintype β]

theorem sum_square (w a : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) :
    (∑ j, w j * a j)^2 ≤ ∑ j, w j * a j ^ 2 := by
  have he := (show Even (2:ℕ) by decide).convexOn_pow (𝕜 := ℝ)
  simpa only [smul_eq_mul] using! he.map_sum_le (t := univ) (w := w) (p := a)
    (fun j _ => hw j) ht (fun _ _ => Set.mem_univ _)

theorem mean_square_add [Nonempty ι] (f g : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : energy f ≤ a^2) (hg : energy g ≤ b^2) :
    energy (fun i => f i + g i) ≤ (a+b)^2 := by
  have h := expect_mul_sq_le_sq_mul_sq univ f g
  have h' : (𝔼 i, f i*g i) ≤ a*b := by
    apply le_of_sq_le_sq _ (mul_nonneg ha hb)
    rw [mul_pow]
    exact h.trans (mul_le_mul hf hg (energy_nonneg _) (sq_nonneg _))
  have he : energy (fun i => f i + g i) = energy f + 2*(𝔼 i, f i*g i) + energy g := by
    unfold energy
    rw [mul_expect, ← expect_add_distrib, ← expect_add_distrib]
    exact expect_congr rfl fun i _ => by ring
  rw [he]
  linarith

namespace Weights
variable (W : Weights α)

theorem avg_le (hτ : 0 < τ) (x : α) (s : β → α) {f : β → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ t, f t ≤ c) : W.avg τ x s f ≤ c := by
  apply le_trans _ (show (∑ j, W.w x j * c) ≤ c by rw [← sum_mul, W.total, one_mul])
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (W.nonneg _ _)
  have hb := W.mass_nn s j
  rw [div_le_iff₀ (by positivity), mul_add]
  apply le_add_of_nonneg_of_le (mul_nonneg hc hτ.le)
  rw [mul_comm, mass, expect_mul]
  exact expect_le_expect fun t _ => mul_le_mul_of_nonneg_left (hf t) (W.nonneg _ _)

theorem avg_square (hτ : 0 < τ) (x : α) (s : β → α) (f : β → ℝ) :
    W.avg τ x s f ^ 2 ≤ W.avg τ x s (fun t => f t ^ 2) := by
  let c := W.avg τ x s f
  have he : W.avg τ x s (fun t => (f t-c)^2) =
      W.avg τ x s (fun t => f t^2) - 2*c*W.avg τ x s f + c^2*W.avg τ x s (fun _ => 1) := by
    unfold avg
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hm : W.moment s (fun t => (f t-c)^2) j =
        W.moment s (fun t => f t^2) j - 2*c*W.moment s f j + c^2*W.moment s (fun _ => 1) j := by
      unfold moment
      rw [mul_expect, mul_expect, ← expect_sub_distrib, ← expect_add_distrib]
      exact expect_congr rfl fun t _ => by ring
    rw [hm]
    ring
  have h := W.avg_nonneg hτ x s (f := fun t => (f t-c)^2) (fun _ => sq_nonneg _)
  rw [he] at h
  have h1 := W.avg_le hτ x s (f := fun _ => 1) zero_le_one (fun _ => le_rfl)
  change c^2 ≤ _
  change 0 ≤ _ - 2*c*c + _ at h
  nlinarith [mul_le_of_le_one_right (sq_nonneg c) h1]

theorem avg_expect (x : α) (s : β → α) (f : ι → β → ℝ) :
    (𝔼 r, W.avg τ x s (f r)) = W.avg τ x s (fun t => 𝔼 r, f r t) := by
  unfold avg moment
  rw [expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_expect, ← expect_div, expect_comm]
  simp only [mul_expect]

theorem avg_mse (hτ : 0 < τ) (x : α) (s : β → α) (f : ι → β → ℝ)
    (hf : ∀ t, (𝔼 r, f r t ^ 2) ≤ γ^2) :
    (𝔼 r, W.avg τ x s (f r)^2) ≤ γ^2 := by
  apply le_trans (expect_le_expect (s := univ) (fun r _ => W.avg_square hτ x s (f r)))
  rw [avg_expect]
  exact W.avg_le hτ x s (sq_nonneg _) hf

theorem avg_compare (hτ : 0 < τ) (x : α) (s : β → α) {f g : β → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hfg : ∀ t, |f t - g t| ≤ c) :
    |W.avg τ x s f - W.avg τ x s g| ≤ c := by
  rw [abs_le]
  have h1 := W.avg_le hτ x s hc (f := fun t => f t-g t) (fun t => (abs_le.mp (hfg t)).2)
  have h2 := W.avg_le hτ x s hc (f := fun t => g t-f t)
    (fun t => by linarith [(abs_le.mp (hfg t)).1])
  rw [avg_sub] at h1 h2
  exact ⟨by linarith,h1⟩

#print axioms avg_mse
end Weights
end Cyclic.Gowers.Glue
