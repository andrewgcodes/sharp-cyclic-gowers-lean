import OrdersMomentsTagFree

/-! A single positive tolerance depending on arity alone works for all
the joint estimates. The integer cochain estimate also extends to all
tolerances by taking zero when its claimed exception bound reaches one. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k : ℕ} {H J : Type} [AddCommGroup H] [Fintype H]

def radius (k : ℕ) : ℝ :=
  min (threshold k / (4 * k * volume k + 1))
    (min ((1/4) / (volume k * k * 8 * descentCost k + 1))
      ((1/4) / (volume k * k * (1 + repairCost k * 3) + 1)))

lemma radius_pos (k : ℕ) : 0 < radius k := by
  have ht := threshold_pos k
  have hv := volume_pos k
  have hd := descentCost_pos k
  have hr := repairCost_pos k
  unfold radius
  positivity

lemma scale_cap {a η t : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hle : η ≤ t / (a+1)) :
    a * η ≤ t := by
  rw [le_div_iff₀ (by positivity)] at hle
  linarith

theorem tolerance {η : ℝ} (hη : 0 ≤ η) (hle : η ≤ radius k) :
    Small k (4*η) ∧ BaseSmall k η := by
  have hv := volume_pos k
  have hd := descentCost_pos k
  have hr := repairCost_pos k
  rw [radius,le_min_iff,le_min_iff] at hle
  have h₁ := scale_cap (by positivity) hη hle.1
  have h₂ := scale_cap (by positivity) hη hle.2.1
  have h₃ := scale_cap (by positivity) hη hle.2.2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · convert h₁ using 1; ring
  · convert h₂ using 1; ring
  · have h : 0 ≤ k * (volume k * η) := by positivity
    linarith only [h,h₁]
  · unfold loss
    convert h₃ using 1; ring

theorem integer_cochain_all {s : Word k} {r : Params k H → J → ℤ} {η B : ℝ}
    (hη : 0 ≤ η) (hr : Approx s r η) (hb : 0 ≤ B) (hm : ∀ c j, |(r c j : ℝ)| ≤ B) :
    ∃ f : H → J → ℝ, (∀ x j, |f x j| ≤ volume k * (volume k * B)) ∧
      (∀ c, ∃ z : J → ℤ, diff s f c = castRow z) ∧
      pr (fun c => diff s f c ≠ castRow (r c)) ≤ repairCost k * η := by
  by_cases hs : k * (volume k * η) ≤ threshold k
  · exact integer_cochain hη hr hb hm hs
  have ht := threshold_pos k
  have hv := volume_pos k
  refine ⟨0,?_,?_,(pr_range _).2.trans ?_⟩
  · intro x j
    simp only [Pi.zero_apply,abs_zero]
    positivity
  · exact fun c => ⟨0,by ext; simp [diff,signed,castRow]⟩
  · have h₁ : 1 ≤ k * (volume k * η) / threshold k :=
      (one_le_div ht).mpr (le_of_not_ge hs)
    have h₂ : 0 ≤ volume k * η := mul_nonneg hv.le hη
    rw [repairCost,show 2 * (volume k * (k / threshold k) + volume k) * η =
      2 * (k * (volume k * η) / threshold k + volume k * η) by ring]
    linarith only [h₁,h₂]

#print axioms radius_pos
#print axioms tolerance
#print axioms integer_cochain_all
end Cyclic.Orders.Moments
end
