import SharpDenomGaugePoly
import SharpDenomGaugeKernel

/-! Central gauge on the original real cover: regularity, automorphy
of the translated product, and the common alternating obstruction. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable (U : Split (M G χ))
open scoped Matrix


open scoped ComplexConjugate

theorem Γ_horizontal_continuous (l : MidFreq G) :
    Continuous (fun a => Γ G χ U (a,l)) := by
  have hu := (actPart G χ U).continuous_of_finiteDimensional
  have ht := (passPart G χ U).continuous_of_finiteDimensional
  have hs := (lift G 1).continuous_of_finiteDimensional
  have hC {u v : Horiz G → Horiz G} (h₁ : Continuous u) (h₂ : Continuous v) :
      Continuous (fun a => pairing l (C G (u a) (v a))) :=
    (pairing l).continuous_of_finiteDimensional.comp
      ((part G 2).continuous_of_finiteDimensional.comp
        (G.continuous_mul.comp ((hs.comp h₁).prodMk (hs.comp h₂))))
  have hH := H_continuous G χ
  have hq := ((hH.comp (ht.prodMk ht)).div_const 3).add
    ((hH.comp (ht.neg.prodMk ht.neg)).div_const 6)
  exact (((hC hu ht).add (hH.comp (hu.prodMk ht))).add hq).add ((hC ht ht).div_const 2)

theorem Γ_measurable : Measurable (Γ G χ U) :=
  measurable_from_prod_countable_left fun l => (Γ_horizontal_continuous G χ U l).measurable

theorem gaugePhase_measurable :
    Measurable (fun x : Cover G × Period G => gaugePhase G χ U x.2 x.1) := by
  have h := Γ_measurable G χ U
  have hv : Measurable (shiftVector G χ) := measurable_of_countable _
  have hx : Measurable (fun x : Cover G × Period G => x.1 + shiftVector G χ x.2) :=
    measurable_fst.add (hv.comp measurable_snd)
  unfold gaugePhase
  exact ((phase_measurable G χ).add (h.comp hx)).sub (h.comp measurable_fst)

theorem gauged_measurable {f : G.Space → ℂ} (hf : Continuous f) :
    Measurable (gauged G f χ U) := by
  have he : Continuous Gowers.e := by unfold Gowers.e; fun_prop
  exact (he.measurable.comp (Γ_measurable G χ U)).mul (measurable_mode G hf χ)

variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)} {l₀ : MidFreq G}

theorem gaugeForm_skew (hT : Radical G χ W T) {z w : Horiz G}
    (hz : z ∈ T) (hw : w ∈ T) (l₀ : MidFreq G) :
    gaugeForm G χ U l₀ z w - gaugeForm G χ U l₀ w z = obstruction G χ l₀ z w := by
  rw [← gaugeB_bilinear G χ U hT hw,← gaugeB_bilinear G χ U hT hz,
    gaugeB_skew G χ U hT hz hw,obstruction_apply,evenA_eq G χ (hT.passive hz) (hT.passive hw)]

theorem gauged_delta_shift (hT : Radical G χ W T) {z : Horiz G} (hz : z ∈ T)
    {x : Cover G} (hx : coset G W l₀ x.2) (f : G.Space → ℂ) (n : Period G) :
    Gowers.delta (z,0) (gauged G f χ U) (x + shiftVector G χ n) =
      Gowers.e (-(gaugeForm G χ U l₀ (realZ n) z)) * Gowers.delta (z,0) (gauged G f χ U) x := by
  rw [Gowers.delta,add_right_comm x,gauged_shift,gauged_shift,
    gaugePhase_bilinear G χ U hT hz hx,Gowers.delta,map_mul,← Gowers.e_neg,
    mul_mul_mul_comm,← Twist.phase_add]
  rw [show ∀ a b : ℝ, a + -(a+b) = -b by intros; ring]

#print axioms Γ_measurable
#print axioms gaugePhase_measurable
#print axioms gauged_cube
#print axioms gaugePhase_passive
#print axioms gaugePhase_radical
#print axioms gaugePhase_degree
#print axioms gaugePhase_difference
#print axioms gaugeForm_skew
#print axioms gauged_delta_shift
#print axioms passive_projection
end Cyclic.Sharp.Vertical
end
