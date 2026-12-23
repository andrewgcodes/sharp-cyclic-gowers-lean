import SharpGowersEdgeDefs

/-! Integrating eight estimates on parallel edges with a common gain. -/

noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ} {M : Corner4 → IMat d} {B : Forms4 d} {θ : Phases4 d} {F : Family4 d}

theorem corner_card : Fintype.card Corner = 8 := by simp [Corner]

theorem eighth (x : ℝ) (hx : 0 ≤ x) : (x^((1:ℝ)/8))^8 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem holder_eight {X : Type} [MeasurableSpace X] {μ : Measure X}
    (v : Corner → X → ℝ) (hv : ∀ j x, 0 ≤ v j x) (hi : ∀ j, Integrable (v j) μ)
    (g : X → ℂ) (hg : ∀ x, ‖g x‖^8 ≤ ∏ j, v j x) :
    ‖∫ x, g x ∂μ‖^8 ≤ ∏ j, ∫ x, v j x ∂μ := by
  have he (x) : ‖g x‖ ≤ ∏ j, (v j x)^((1:ℝ)/8) := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _)
      (prod_nonneg (fun j _ => Real.rpow_nonneg (hv j x) _)) (show (8:ℕ) ≠ 0 by decide)).mp
    rw [← prod_pow]
    simpa only [eighth _ (hv _ _)] using hg x
  have hh := holder v hv hi (fun _ => (1:ℝ)/8)
    (by rw [sum_const,card_univ,corner_card]; norm_num)
    (fun _ => by norm_num) (fun x => ‖g x‖) (fun _ => norm_nonneg _) he
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans hh) 8)
  rw [← prod_pow]
  exact le_of_eq (prod_congr rfl fun j _ => eighth _ (integral_nonneg (hv j)))

theorem Conditions.nice {M : IMat d} {B : Vec d → Vec d → ℝ} {θ : Z d → ℂ}
    {f : Vec d → ℂ} (h : Conditions M B θ f) : Nice (cellFun f) := by
  obtain ⟨C,hC⟩ := h.bounded
  exact ⟨h.measurable.comp (Ext.measurable_rep _),C,fun _ => hC _⟩

theorem pairSize_eq (h : ∀ w, Conditions (M w) (B w) (θ w) (F w)) (i : Fin 4) (w : Corner) (t : Torus d) :
    pairSize (cellFun (lowerFace F i w)) (cellFun (upperFace F i w)) t =
      normSq (paired (lowerFace F i) (upperFace F i) (Ext.rep t) w) := by
  unfold pairSize normSq
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he := (h (high i w)).norm_periodic.add x t
  dsimp only [paired,norm_mul,Complex.norm_conj,mul_pow,cellFun]
  change ‖F (low i w) (Ext.rep x)‖ ^ 2 * ‖F (high i w) (Ext.rep (x+t))‖ ^ 2 =
    ‖F (low i w) (Ext.rep x) * conj (F (high i w) (Ext.rep x+Ext.rep t))‖ ^ 2
  rw [norm_mul,Complex.norm_conj,mul_pow,he]

theorem cost_power (x : ℝ) (hx : 0 ≤ x) :
    (x^((5:ℝ)/16))^8 = x^((5:ℝ)/2) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem integrate_pairs (h : ∀ w, Conditions (M w) (B w) (θ w) (F w)) (i : Fin 4) {gain : ℝ} (hg : 0 ≤ gain)
    (g : Torus d → ℂ) (hp : ∀ t, ‖g t‖^8 ≤
      ∏ w, gain * normSq (paired (lowerFace F i) (upperFace F i) (Ext.rep t) w)^4) :
    ‖∫ t, g t ∂haar d‖ ≤ gain * majorant F := by
  let f₁ := fun w => cellFun (lowerFace F i w)
  let f₂ := fun w => cellFun (upperFace F i w)
  let v := fun w t => gain * (pairSize (f₁ w) (f₂ w) t)^4
  have h₁ (w) : Nice (f₁ w) := (h _).nice
  have h₂ (w) : Nice (f₂ w) := (h _).nice
  have hv (w t) : 0 ≤ v w t := mul_nonneg hg (by positivity)
  have hi (w) : Integrable (v w) (haar d) :=
    (pairSize_int (h₁ w) (h₂ w)).const_mul _
  have he (t : Torus d) : ‖g t‖^8 ≤ ∏ w, v w t := by
    simp only [v, f₁, f₂, pairSize_eq h]
    exact hp t
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hg (majorant_nn _))
    (by decide : (8:ℕ) ≠ 0)).mp
  apply le_trans (holder_eight v hv hi g he)
  rw [majorant_pair F i,mul_pow,← prod_pow]
  have hconst : gain^8 = ∏ _ : Corner, gain := by rw [prod_const,card_univ,corner_card]
  rw [hconst,← prod_mul_distrib]
  apply prod_le_prod (fun w _ => integral_nonneg (hv w))
  intro w _
  rw [mul_pow,cost_power _ (volumeMass_nn _),cost_power _ (volumeMass_nn _)]
  unfold v
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (young (h₁ w) (h₂ w)) hg

#print axioms integrate_pairs
end Cyclic.Sharp.Twist
