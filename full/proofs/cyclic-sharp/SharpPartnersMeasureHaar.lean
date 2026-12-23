import SharpPartnersMeasureDefs
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] [MeasurableSpace G]

def complete4 (z : Three G) : Four G :=
  (z.1,z.2.1,z.2.2,z.2.1+z.2.2-z.1)

@[fun_prop] lemma complete4_measurable [MeasurableAdd₂ G] [MeasurableNeg G] :
    Measurable (complete4 (G:=G)) := by
  unfold complete4
  fun_prop

variable (m : Measure G) [SFinite m]

omit [AddCommGroup G] [SFinite m] in
lemma preserves {f : Three G → Three G} (hf : Measurable f)
    (h : ∀ g : Three G → ℝ≥0∞, Measurable g →
      (∫⁻ z, g (f z) ∂m.prod (m.prod m)) = ∫⁻ z, g z ∂m.prod (m.prod m)) :
    MeasurePreserving f (m.prod (m.prod m)) (m.prod (m.prod m)) := by
  refine ⟨hf,Measure.ext fun s hs => ?_⟩
  have hi : Measurable (s.indicator (1 : Three G → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,lintegral_map hi hf,h _ hi,lintegral_indicator_one hs]

variable [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant]

lemma omit1_preserving [m.IsNegInvariant] :
    MeasurePreserving (omit1 ∘ complete4) (m.prod (m.prod m)) (m.prod (m.prod m)) := by
  apply preserves m (by unfold omit1 complete4; fun_prop)
  intro g hg
  rw [lintegral_prod_symm _ (by unfold omit1 complete4; fun_prop),
    lintegral_prod g hg.aemeasurable,
    lintegral_prod _ (by unfold omit1 complete4; fun_prop)]
  refine lintegral_congr (fun y => ?_)
  rw [lintegral_prod _ (by fun_prop)]
  exact lintegral_congr (fun z => lintegral_sub_left_eq_self (μ := m) (fun u => g (y,z,u)) (y+z))

lemma omit2_preserving :
    MeasurePreserving (omit2 ∘ complete4) (m.prod (m.prod m)) (m.prod (m.prod m)) := by
  apply preserves m (by unfold omit2 complete4; fun_prop)
  intro g hg
  rw [lintegral_prod _ (by unfold omit2 complete4; fun_prop),lintegral_prod g hg.aemeasurable]
  refine lintegral_congr (fun x => ?_)
  rw [lintegral_prod_symm _ (by unfold omit2 complete4; fun_prop),lintegral_prod _ (by fun_prop)]
  refine lintegral_congr (fun z => ?_)
  change (∫⁻ y, g (x,z,y+z-x) ∂m) = _
  simp_rw [show ∀ y, y+z-x=z-x+y by intro; abel]
  exact lintegral_add_left_eq_self (fun u => g (x,z,u)) _

lemma omit3_preserving :
    MeasurePreserving (omit3 ∘ complete4) (m.prod (m.prod m)) (m.prod (m.prod m)) := by
  apply preserves m (by unfold omit3 complete4; fun_prop)
  intro g hg
  rw [lintegral_prod _ (by unfold omit3 complete4; fun_prop),lintegral_prod g hg.aemeasurable]
  refine lintegral_congr (fun x => ?_)
  conv_lhs => rw [lintegral_prod _ (by unfold omit3 complete4; fun_prop)]
  conv_rhs => rw [lintegral_prod _ (by fun_prop)]
  refine lintegral_congr (fun y => ?_)
  change (∫⁻ z, g (x,y,y+z-x) ∂m) = _
  simp_rw [show ∀ z, y+z-x=y-x+z by intro; abel]
  exact lintegral_add_left_eq_self (fun u => g (x,y,u)) _

omit [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant] [SFinite m] in
lemma omit4_preserving :
    MeasurePreserving (omit4 ∘ complete4) (m.prod (m.prod m)) (m.prod (m.prod m)) :=
  MeasurePreserving.id _

#print axioms omit1_preserving
#print axioms omit2_preserving
#print axioms omit3_preserving

end Cyclic.Sharp.Euclid
end
