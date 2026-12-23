import GowersMoments

/-! Normalized empirical means from all nonempty subset sums. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

open CyclicSampling

def rows (m : ℕ) : Finset (Finset (Fin m)) := univ.erase ∅
abbrev Sample (m : ℕ) := ↥(rows m)
def count (m : ℕ) : ℝ := (rows m).card
def point (y : Fin m → ZMod p) (ω : Sample m) : ZMod p := sample ω.val y
def estimate (y : Fin m → ZMod p) (f : ZMod p → ℝ) := 𝔼 ω : Sample m, f (point y ω)

theorem count_eq (m : ℕ) : count m = (2:ℝ)^m - 1 := by
  have hn : 1 ≤ (2:ℕ)^m := Nat.one_le_pow m 2 (by decide)
  simp [count,rows,card_erase_of_mem, Nat.cast_sub hn]

theorem sample_nonempty (hm : 0 < m) : Nonempty (Sample m) :=
  ⟨⟨{⟨0,hm⟩},mem_erase.mpr ⟨singleton_ne_empty _, mem_univ _⟩⟩⟩

theorem count_pos (hm : 0 < m) : 0 < count m :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (by obtain ⟨ω⟩ := sample_nonempty hm; exact ⟨_,ω.property⟩))

theorem center_variance [Fintype α] [Nonempty α] (f : α → ℝ) :
    energy (fun x => f x - 𝔼 i, f i) = energy f - (𝔼 i, f i)^2 := by
  let c := 𝔼 i, f i
  have h (x : α) : (f x - c)^2 = (f x ^ 2 - 2*c*f x) + c^2 := by ring
  change (𝔼 x, (f x - c)^2) = _
  simp only [h,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← mul_expect]
  unfold energy c
  ring

theorem estimate_center (hm : 0 < m) (f : ZMod p → ℝ) (hf : ∑ x, f x = 0) :
    (𝔼 y : Fin m → ZMod p, estimate y f ^ 2) = energy f / count m := by
  have hs (ω : Finset (Fin m)) (h : ω ∈ rows m) := nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
  have he := variance_sum (rows m) hs f hf
  have hn : ((rows m).card : ℝ) ≠ 0 := (count_pos hm).ne'
  have hp : (Fintype.card (ZMod p):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hy : (Fintype.card (Fin m → ZMod p):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq (x : Fin m → ZMod p) := sum_coe_sort (rows m) (fun ω => f (sample ω x))
  simp only [estimate,point,energy,count,Fintype.expect_eq_sum_div_card,Fintype.card_coe,
    heq,div_pow,← sum_div]
  field_simp
  linarith only [he]

theorem estimate_mse (hm : 0 < m) {f : ZMod p → ℝ} (hf : unit f) :
    (𝔼 y : Fin m → ZMod p, (estimate y f - 𝔼 x, f x) ^ 2) ≤ 1 / count m := by
  let _ : Nonempty (Sample m) := sample_nonempty hm
  let g := fun x => f x - 𝔼 t, f t
  have hg : (∑ x, g x) = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_mul_expect,
      sub_self]
  have he (y : Fin m → ZMod p) : estimate y f - (𝔼 x, f x) = estimate y g := by
    simp only [estimate,g,expect_sub_distrib,Fintype.expect_const]
  simp only [he]
  rw [estimate_center hm _ hg]
  apply div_le_div_of_nonneg_right _ (count_pos hm).le
  unfold g
  rw [center_variance]
  exact (sub_le_self _ (sq_nonneg _)).trans hf.energy_le

theorem ratio_mse (hm : 0 < m) (hτ : 0 < τ) {w f : ZMod p → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hw' : ∀ t, w t ≤ 1) (hf : unit f) :
    (𝔼 y : Fin m → ZMod p,
      (estimate y (fun t => w t * f t)/(τ + estimate y w) -
      (𝔼 t, w t * f t)/(τ + 𝔼 t, w t)) ^ 2) ≤ 4 / (τ^2 * count m) := by
  let g := fun t => w t * f t
  have hg : unit g := fun t => by
    rw [show g t = _ from rfl, abs_mul, abs_of_nonneg (hw _)]
    exact mul_le_one₀ (hw' t) (abs_nonneg _) (hf t)
  have ha : |𝔼 t, g t| ≤ 𝔼 t, w t := by
    apply le_trans (abs_expect_le _ _)
    refine expect_le_expect fun t _ => ?_
    unfold g
    rw [abs_mul, abs_of_nonneg (hw _)]
    exact mul_le_of_le_one_right (hw _) (hf _)
  let errTerm := fun (v : ZMod p → ℝ) (y : Fin m → ZMod p) => estimate y v - 𝔼 t, v t
  have hb (y : Fin m → ZMod p) : 0 ≤ estimate y w := expect_nonneg fun _ _ => hw _
  calc
    _ ≤ 𝔼 y : Fin m → ZMod p, (2*(errTerm g y)^2 + 2*(errTerm w y)^2)/τ^2 := by
      refine expect_le_expect fun y _ => ?_
      have h := ratio_error (a' := estimate y g) ha (hb y) hτ
      rw [← sq_abs]
      apply le_trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      change (|errTerm g y| + |errTerm w y|)^2 ≤ _
      nlinarith [sq_abs (errTerm g y), sq_abs (errTerm w y),
        sq_nonneg (|errTerm g y| - |errTerm w y|)]
    _ ≤ _ := by
      rw [← expect_div, expect_add_distrib, ← mul_expect, ← mul_expect, mul_comm (τ^2),
        div_mul_eq_div_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      unfold errTerm
      have hwu : unit w := fun t => by rw [abs_of_nonneg (hw t)]; exact hw' t
      rw [show (4:ℝ)/count m = 4*(1/count m) by ring]
      linarith [estimate_mse hm hg, estimate_mse hm hwu]

#print axioms estimate_mse
#print axioms ratio_mse
end Cyclic.Gowers.Glue
