import SharpCoordConditionalIntegral
import SharpPartnersConcentration
import SharpDescentCover

/-! Pointwise conditional bounds with the rank computed on the actual
pair of active labels in the extension, including the reduction carry. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord
open scoped Matrix
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))
  {f : G.Space → ℂ}

theorem I_bound (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (z : Star.Param (Ext U.active)) :
    ‖I G f χ U z‖ ≤ Star.bound (p G f χ U) z := by
  rw [I_eq_mean4 G χ U hf hb,← family_majorant]
  exact (joint G χ U hf hb (activeAt z) (labelAt z) (vertex_affine _ _)).bound

theorem I_edge :
    ∃ C : ℕ, ∀ {d : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))
      {f : G.Space → ℂ}, Continuous f → (∀ x, ‖f x‖ ≤ 1) → ∀ {k : ℕ}, 2 ≤ k →
      ∀ z : Star.Param (Ext U.active),
        C*k < Nil.rankOn (Mrat G χ).ker
          (form G (rat z.1.label - rat (z.1+z.2.1).label)) →
        ‖I G f χ U z‖ ≤ eps k * Star.bound (p G f χ U) z := by
  obtain ⟨C,hC⟩ := Twist.edge_bound
  refine ⟨C,?_⟩
  intro d G χ U f hf hb k hk z hr
  rw [← edge_rank G χ U z] at hr
  rw [I_eq_mean4 G χ U hf hb,← family_majorant]
  exact hC hk (joint G χ U hf hb (activeAt z) (labelAt z) (vertex_affine _ _)) 0 hr

theorem I_data (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Star.Base (Ext.μ U.active) (p G f χ U) ∧ Measurable (I G f χ U) ∧
    (∀ᵐ z ∂Star.law (Ext.μ U.active), ‖I G f χ U z‖ ≤ Star.bound (p G f χ U) z) ∧
    (∫ z, I G f χ U z ∂Star.law (Ext.μ U.active)) = topIntegral G f χ ∧
    Star.Hereditary (Ext.μ U.active) (p G f χ U) (I G f χ U) := by
  rw [topIntegral_mixed G hf hb χ]
  exact Star.conditional_data U.ext_haar_symm U.measurable_extEquiv (coverPhase_valid G χ)
    (cellMode_measurable G hf χ) (cellMode_unit G hb χ) (cellMode_square G hf hb χ)

/-- The conditional mean has the positive sign required by the star estimate. -/
theorem I_re (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ z, I G f χ U z ∂Star.law (Ext.μ U.active)).re = ‖topIntegral G f χ‖ := by
  rw [(I_data G χ U hf hb).2.2.2.1,topIntegral_mixed G hf hb χ]
  have hT := coverPhase_valid G χ
  obtain ⟨t,ht,_,he⟩ := hT.split 0
  have hm : Reflect.Masked (Star.power (cellMode G f χ)) (Reflect.same (cellMode G f χ)) := by
    refine ⟨fun _ => cellMode_measurable G hf χ,fun w x => ?_⟩
    rw [Star.power,← Real.rpow_mul (norm_nonneg _),show (16/5:ℝ)*(5/16)=1 by norm_num,
      Real.rpow_one]
    exact le_rfl
  have h := Reflect.positive_off (cellMode_power G hf hb χ) hT
    (show Reflect.Factor (coverPhase G χ) 0 t from ⟨ht,he⟩) hm
  rw [show Reflect.off (Reflect.same (cellMode G f χ)) 0 =
    Reflect.same (cellMode G f χ) by rfl] at h
  rw [h,Complex.ofReal_re,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]

#print axioms I_re
#print axioms I_eq_mean4
#print axioms I_bound
#print axioms I_edge
#print axioms I_data
end Cyclic.Sharp.Vertical.Mode
