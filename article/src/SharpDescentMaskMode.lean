import SharpDescentMaskIntegral
import SharpCoordModeRegular

/-! Apply the mask identity to an actual nilmanifold in ordered
coordinates. The horizontal coefficients use the unreduced real lift.
The second frequencies are parametrized by a base and four increments. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Coord
set_option autoImplicit false

variable {d : ℕ} (G : Model d)

abbrev BaseArgs := Mask 1 (count G 1)
abbrev FreqArgs := Directions (count G 2)

def topInput (f : G.Space → ℂ) (χ : Z (count G 3)) (a : BaseArgs G)
    (w : Vtx) (x : Torus (count G 2)) := topMode G f (realMask a w) χ x

def affineProduct (f : G.Space → ℂ) (χ : Z (count G 3)) (p : FreqArgs G) (a : BaseArgs G) :=
  weight (fun w => mode G f (realMask a w) (Gowers.vertex p.1 p.2 w) χ)

variable {f : G.Space → ℂ}

lemma topInput_meas (hf : Measurable f) (χ : Z (count G 3)) (w : Vtx) :
    Measurable (fun p : BaseArgs G × Torus (count G 2) => topInput G f χ p.1 w p.2) := by
  let g := fun (p : BaseArgs G × Torus (count G 2)) z => f (Q G (realMask p.1 w) p.2 z)
  have hg : Measurable (fun p : (BaseArgs G × Torus (count G 2)) × Torus (count G 3) =>
      g p.1 p.2) :=
    hf.comp ((continuous_Q G).measurable.comp
      (((measurable_realMask w).comp measurable_fst.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  exact coeff_measurable (g := g) hg χ

lemma topInput_bound (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) (a : BaseArgs G)
    (w : Vtx) (x : Torus (count G 2)) : ‖topInput G f χ a w x‖ ≤ 1 :=
  topMode_bound G hb _ _ _

theorem affineProduct_integrable (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (χ : Z (count G 3)) (p : FreqArgs G) :
    Integrable (affineProduct G f χ p) (maskMeasure 1 (count G 1)) :=
  modes_integrable (f := topInput G f χ) (topInput_meas G hf χ) (topInput_bound G hb χ)
    (Gowers.vertex p.1 p.2)

theorem topIntegral_sum (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    HasSum (fun p : FreqArgs G =>
      ∫ a, affineProduct G f χ p a ∂maskMeasure 1 (count G 1)) (topIntegral G f χ) :=
  mask_two_directions (μ := maskMeasure 1 (count G 1)) (f := topInput G f χ)
    (topInput_meas G hf χ) (topInput_bound G hb χ)

theorem topIntegral_abs (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    Summable (fun p : FreqArgs G =>
      ∫ a, ‖affineProduct G f χ p a‖ ∂maskMeasure 1 (count G 1)) := by
  let e := (affine_equiv (count G 2)).trans (affineLabels (count G 2))
  let u := fun q : Labels 2 (count G 2) => ∫ a, ‖modes (topInput G f χ a) q.val‖
    ∂maskMeasure 1 (count G 1)
  have hu : Summable u := integrated_absolute (f := topInput G f χ)
    (topInput_meas G hf χ) (topInput_bound G hb χ) le_rfl
  exact (e.summable_iff (f := u)).mpr hu

theorem topIntegral_eq (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    topIntegral G f χ =
      ∑' p : FreqArgs G, ∫ a, weight (fun w =>
        mode G f (realMask a w) (Gowers.vertex p.1 p.2 w) χ) ∂maskMeasure 1 (count G 1) :=
  (topIntegral_sum G hf hb χ).tsum_eq.symm

#print axioms affineProduct_integrable
#print axioms topIntegral_sum
#print axioms topIntegral_abs
#print axioms topIntegral_eq

end Cyclic.Sharp.Vertical
