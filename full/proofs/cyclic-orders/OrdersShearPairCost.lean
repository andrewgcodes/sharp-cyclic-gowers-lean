import OrdersShearCommon

/-! Use separate paths in the two factors and a single
guard for their joint displacement. Neither the endpoints
nor the parameter choices are required to be independent. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {v w : Vec (dim k r)} {P : Coefficients k r} {x y : Shifts k r}
variable {B : ℝ}
open Gowers
open Control.Period (phase_norm)
variable {L : ℝ} {a b : ℂ}
variable {l s : ℕ} {Q : Coefficients l s} {x' y' : Shifts l s} {M : ℝ}


def wordCosts (P : Coefficients k r) (x y : Shifts k r) :=
  (raw k r).model.costs Nil.Model.isAxis (point (nearest P) x) (point (nearest P) y)

lemma cost_nonneg (h : L ∈ wordCosts P x y) : 0 ≤ L := by
  obtain ⟨_,hc,_⟩ := h
  exact hc.nonneg

theorem pair_cost (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hx' : ‖x'‖ ≤ B) (hy' : ‖y'‖ ≤ B) (hg : JointGuard B x y x' y' a b)
    (h : L ∈ wordCosts P x y) (h' : M ∈ wordCosts Q x' y') :
    ‖b*e (evaluate P y + evaluate Q y') - a*e (evaluate P x + evaluate Q x')‖ ≤
      jointRate k r l s B * (L+M) := by
  obtain ⟨ha,hb,hs⟩ := hg
  have h₀ := cost_nonneg h
  have h₁ := cost_nonneg h'
  have h₂ := zero_le_one.trans hB
  by_cases hl : L+M ≤ 1
  · obtain ⟨z,hz,hi,he⟩ := word_phase hB hx hy h (by linarith)
    obtain ⟨z',hz',hi',he'⟩ := word_phase hB hx' hy' h' (by linarith)
    obtain ⟨hw,ht⟩ := hs z z' hi hi'
    have hmax : max ‖z‖ ‖z'‖ ≤ L+M := max_le (hz.trans (le_add_of_nonneg_right h₁))
      (hz'.trans (le_add_of_nonneg_left h₀))
    have hr := mul_le_mul_of_nonneg_left hmax h₂
    have hp := phaseRate_nonneg k r hB
    have hq := phaseRate_nonneg l s hB
    refine common_weight ha h₂ (add_nonneg h₀ h₁) (add_nonneg hp hq) (hw.trans hr) ?_
    rcases ht with ⟨h₃,h₄⟩|hs'
    · left
      rw [add_mul]
      exact (sum_phases _ _ _ _).trans (add_le_add
        ((he h₃).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₁) hp))
        ((he' h₄).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₀) hq)))
    exact Or.inr (hs'.trans hr)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,phase_norm,phase_norm,mul_one,mul_one]
  have hj := jointRate_ge k r l s hB
  exact (show ‖b‖ + ‖a‖ ≤ 2 by linarith).trans (hj.trans
    (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 2).trans hj) (le_of_not_ge hl)))

#print axioms cost_nonneg
#print axioms pair_cost

end Cyclic.Orders.Joint.Shear
end
