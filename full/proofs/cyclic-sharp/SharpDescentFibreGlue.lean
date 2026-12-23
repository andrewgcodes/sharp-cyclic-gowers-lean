import SharpDescentFibrePick
import SharpDescentFibreEnvelope
import SharpShortMixed

/-! A bounded resolution by square-slot tests passes directly to the
mixed torus theorem. A single auxiliary choice serves the entire test,
including its frequency labels and both horizontal directions. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {d m t n : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}
    {q : TorusPair d → Ext M × Ext M} {E : TorusPair d → Prop} {γ : TorusPair d → Z t}
    {I : Type} [MeasurableSpace I] {π : Measure I}
    {ψ : I → TorusPair d → ℂ} {F : I → Torus t → Gowers.Slots 2 → Torus d → ℂ}

def slotProduct (F : Torus t → Gowers.Slots 2 → Torus d → ℂ) (z : Torus t)
    (a : TorusPair d) (x : Torus d) := ∏ w, F z w (x+Gowers.dot w a)

structure Resolves (π : Measure I) (H : Torus t → Ext M → ℂ) (q : TorusPair d → Ext M × Ext M)
    (ψ : I → TorusPair d → ℂ) (F : I → Torus t → Gowers.Slots 2 → Torus d → ℂ) : Prop where
  amplitude : Measurable (Function.uncurry ψ)
  amplitude_unit : ∀ i a, ‖ψ i a‖ ≤ 1
  slots : ∀ w, Measurable (fun p : I × Torus t × Torus d => F p.1 p.2.1 w p.2.2)
  slots_unit : ∀ i z w x, ‖F i z w x‖ ≤ 1
  eq : ∀ z a x, (∑' l, Gowers.delta (q a).1 (Gowers.delta (q a).2 (H z)) (Ext.mk M x l)) =
    ∫ i, ψ i a * slotProduct (F i) z a x ∂π

def joint (E : TorusPair d → Prop) (γ : TorusPair d → Z t)
    (ψ : I → TorusPair d → ℂ) (F : I → Torus t → Gowers.Slots 2 → Torus d → ℂ)
    (p : I × Torus t × TorusPair d × Torus d) :=
  mixedTest E γ (ψ p.1) (F p.1) p.2.1 p.2.2.1 p.2.2.2

omit [MeasurableSpace I] in
lemma joint_eq (E : TorusPair d → Prop) (γ : TorusPair d → Z t)
    (ψ : I → TorusPair d → ℂ) (F : I → Torus t → Gowers.Slots 2 → Torus d → ℂ)
    (i : I) (z : Torus t) (a : TorusPair d) (x : Torus d) :
    joint E γ ψ F (i,z,a,x) =
      mixedR E γ (fun _ => 1) z a * (ψ i a * slotProduct (F i) z a x) := by
  simp only [joint,mixedTest,mixedR,slotProduct]
  split <;> ring

variable (h : Data H) (hr : Resolves π H q ψ F)

namespace Resolves
include hr

lemma amplitude_meas (i : I) : Measurable (ψ i) :=
  hr.amplitude.comp (measurable_const.prodMk measurable_id)

lemma slot_meas (i : I) (w : Gowers.Slots 2) :
    Measurable (fun zx : Torus t × Torus d => F i zx.1 w zx.2) :=
  (hr.slots w).comp (measurable_const.prodMk measurable_id)

lemma joint_bound (E : TorusPair d → Prop) (γ : TorusPair d → Z t)
    (p : I × Torus t × TorusPair d × Torus d) :
    ‖joint E γ ψ F p‖ ≤ 1 :=
  Mesh.test_bound E γ (hr.amplitude_unit p.1) (hr.slots_unit p.1) _ _

lemma joint_meas (hE : MeasurableSet {a | E a}) (hγ : Measurable γ) :
    Measurable (joint E γ ψ F) := by
  have he : joint E γ ψ F = fun p : I × Torus t × TorusPair d × Torus d =>
      mixedR E γ (fun _ => 1) p.2.1 p.2.2.1 * (ψ p.1 p.2.2.1 *
        slotProduct (F p.1) p.2.1 p.2.2.1 p.2.2.2) :=
    funext fun p => joint_eq E γ ψ F p.1 p.2.1 p.2.2.1 p.2.2.2
  rw [he]
  apply Measurable.mul
  · exact Mesh.mixedR_aux _ _ measurable_snd.snd.fst measurable_snd.fst
      hE hγ measurable_const
  apply Measurable.mul
  · exact hr.amplitude.comp (measurable_fst.prodMk measurable_snd.snd.fst)
  unfold slotProduct
  apply Finset.measurable_prod
  intro w _
  have hv : Measurable (fun p : I × Torus t × TorusPair d × Torus d =>
      p.2.2.2 + Gowers.dot w p.2.2.1) :=
    (vertex_continuous (d := d) w).measurable.comp measurable_snd.snd
  exact (hr.slots w).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk hv))

include h in
lemma expand (E : TorusPair d → Prop) (γ : TorusPair d → Z t) (z : Torus t)
    (a : TorusPair d) :
    mixedR E γ (fun _ => 1) z a * S M H z (q a) =
      ∫ x, ∫ i, joint E γ ψ F (i,z,a,x) ∂π ∂haar d := by
  rw [S,Ext.integral_sum _ (h.square_integrable z (q a)),← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [hr.eq,joint_eq,integral_const_mul]

include h in
theorem select [IsProbabilityMeasure π] (hE : MeasurableSet {a | E a}) (hγ : Measurable γ)
    (hh : eps n ≤ ‖∫ z, ∫ a, mixedR E γ (fun _ => 1) z a * S M H z (q a)
      ∂steps 2 d ∂haar t‖) :
    ∃ i, eps n ≤ (∫ z, ‖∫ a, ∫ x, mixedTest E γ (ψ i) (F i) z a x
        ∂haar d ∂steps 2 d‖ ∂haar t) := by
  simp_rw [hr.expand h E γ] at hh
  exact pick_aux (joint E γ ψ F) (hr.joint_meas hE hγ) (hr.joint_bound E γ) hh

end Resolves

#print axioms Resolves.select

end Cyclic.Sharp.Fibre
