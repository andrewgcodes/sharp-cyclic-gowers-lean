import OrdersGowersAverage
import GowersCS
import CoordDefs

/-! Mixed Haar cube averages. The directions are outside the basepoint
integral, as in the definition of the diagonal average. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Finset
open Coord (Vertex affine)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {s : ℕ}

def mixed (m : Measure X) (s : ℕ) (F : Vertex s → X → ℂ) :=
  ∫ h, ∫ x, Gowers.cube F h x ∂m ∂law m s

namespace Flat
variable {F : Vertex s → X → ℂ}

omit [MeasurableSpace X] in
theorem cube_unit (hb : ∀ w x, ‖F w x‖ ≤ 1) (h : Args s X) (x : X) :
    ‖Gowers.cube F h x‖ ≤ 1 := by
  rw [Gowers.cube,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) (fun w _ => ?_)
  rw [Gowers.norm_twist]
  exact hb w _

omit [MeasurableSpace X] in
theorem face_unit (hb : ∀ w x, ‖F w x‖ ≤ 1) (i : Fin s) (h : Args s X) (x : X) :
    ‖Gowers.face i F h x‖ ≤ 1 := by
  rw [Gowers.face,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) (fun w _ => ?_)
  rw [Gowers.norm_twist]
  exact hb w _

variable [MeasurableAdd₂ X]

theorem term_meas (hF : ∀ w, Measurable (F w)) (w : Vertex s) :
    Measurable fun p : Args s X × X =>
      Gowers.twist w.card (F w (Gowers.vertex p.1 p.2 w)) := by
  have hv : Measurable fun p : Args s X × X => Gowers.vertex p.1 p.2 w :=
    measurable_snd.add (w.measurable_fun_sum fun j _ =>
      (measurable_pi_apply j).comp measurable_fst)
  unfold Gowers.twist
  split
  · exact (hF w).comp hv
  exact Complex.continuous_conj.measurable.comp ((hF w).comp hv)

theorem cube_meas (hF : ∀ w, Measurable (F w)) :
    Measurable (Function.uncurry (Gowers.cube F)) :=
  Finset.measurable_fun_prod univ fun w _ => term_meas hF w

theorem face_meas (hF : ∀ w, Measurable (F w)) (i : Fin s) :
    Measurable (Function.uncurry (Gowers.face i F)) :=
  by
    change Measurable fun p : Args s X × X => Gowers.face i F p.1 p.2
    unfold Gowers.face
    exact Finset.measurable_fun_prod _ fun w _ => term_meas hF w

theorem mean_meas (m : Measure X) [IsProbabilityMeasure m] (hF : ∀ w, Measurable (F w)) :
    Measurable (fun h => ∫ x, Gowers.cube F h x ∂m) :=
  (cube_meas hF).stronglyMeasurable.integral_prod_right.measurable

omit [MeasurableAdd₂ X] in
theorem mean_unit (m : Measure X) [IsProbabilityMeasure m] (hb : ∀ w x, ‖F w x‖ ≤ 1)
    (h : Args s X) : ‖∫ x, Gowers.cube F h x ∂m‖ ≤ 1 :=
  unit_integral (cube_unit hb h)

end Flat
end Cyclic.Orders.Toral
end
