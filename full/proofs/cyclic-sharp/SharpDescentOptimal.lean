import SharpDescent
import SharpLinkMeasurable

/-! Check the lower example directly against the full Haar rank interface. -/
noncomputable section
namespace Cyclic.Sharp.Lower
open MeasureTheory UnitAddTorus Finset
set_option autoImplicit false

theorem not_linear : ¬ HaarRank 4 1 := by
  rintro ⟨C,hC,h⟩
  let r := 6*C + 1
  have hr : 1 ≤ r := by omega
  let δ := eps (5*r)
  have hp : 0 < δ := by unfold δ eps; positivity
  have hu : δ ≤ 1 := by
    exact (div_le_one (by positivity : (0:ℝ) < 2^(5*r))).mpr (one_le_pow₀ (by norm_num))
  obtain ⟨f,hf,hb,he,hm⟩ := arbitrary_mass r hr (by positivity : 0 < (δ/2)^C)
  obtain ⟨S,hS,hF⟩ := h _ δ hp hu f hf.aestronglyMeasurable (Filter.Eventually.of_forall hb) he
  have hl : Real.logb 2 (2/δ) = ((5*r+1:ℕ):ℝ) := by
    rw [show 2/δ = (2:ℝ)^(5*r+1) by unfold δ eps; rw [one_div,div_inv_eq_mul,pow_succ'],
      Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  rw [hl,pow_one] at hS
  have hk : rank S ≤ C * (5*r+1) := by exact_mod_cast hS
  have hlt : C * (5*r+1) < r^2 := by unfold r; nlinarith
  exact (hm S ((rank_diff_le S).trans_lt (hk.trans_lt hlt))).not_ge hF

#print axioms not_linear

end Cyclic.Sharp.Lower
