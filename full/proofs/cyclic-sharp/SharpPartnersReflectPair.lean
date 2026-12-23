import SharpPartnersReflectNorm
import SharpPartnersReflectHaar
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant]
  {p : G → ℝ} {f : G → ℂ} {T : Param G → ℂ} {F : Family G}
variable {t : Four G → ℂ}

def Factor (T : Param G → ℂ) (i : Fin 4) (t : Four G → ℂ) : Prop :=
  Measurable t ∧ ∀ z, T z = t (z.1,others i z) * conj (t (z.1+dirs z i,others i z))

def part (i : Fin 4) (t : Four G → ℂ) (F : Family G) (x : G) (u : Three G) :=
  t (x,u) * Gowers.face i F (fill i 0 u) x

def dual (i : Fin 4) (t : Four G → ℂ) (F : Family G) (z : (G × G) × Three G) :=
  part i t F z.1.1 z.2 * conj (part i t (onFace F i) z.1.2 z.2)

def faceMean (m : Measure G) (i : Fin 4) (t : Four G → ℂ) (F : Family G) (u : Three G) :=
  ∫ x, part i t F x u ∂m

def pair (m : Measure G) (i : Fin 4) (t : Four G → ℂ) (F : Family G) (u : Three G) :=
  faceMean m i t F u * conj (faceMean m i t (onFace F i) u)

variable {i : Fin 4}

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma dual_identity (ht : Factor T i t) (F : Family G) :
    dual i t F ∘ split i = integrand T F := by
  funext z
  rw [Function.comp_apply,integrand,ht.2,split_cube F z i]
  simp only [dual,split,part,map_mul]
  ring

omit [MeasurableNeg G] in
lemma part_meas (hF : Masked p F) (ht : Measurable t) (i : Fin 4) :
    Measurable (fun z : Four G => part i t F z.1 z.2) := by
  apply ht.mul
  apply Finset.measurable_fun_prod
  intro v _
  have he : Measurable (fun z : Four G => Gowers.vertex (fill i 0 z.2) z.1 v) :=
    measurable_fst.add (v.measurable_fun_sum fun j _ => (measurable_fill i _ j).comp measurable_snd)
  unfold Gowers.twist
  split
  · exact (hF.meas _).comp he
  · exact Complex.continuous_conj.measurable.comp ((hF.meas _).comp he)

omit [MeasurableNeg G] in
lemma dual_meas (hF : Masked p F) (ht : Measurable t) (i : Fin 4) : Measurable (dual i t F) :=
  ((part_meas hF ht i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp ((part_meas (hF.onFace i) ht i).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

omit [MeasurableNeg G] [m.IsAddLeftInvariant] in
lemma mean_meas (hF : Masked p F) (ht : Measurable t) (i : Fin 4) :
    StronglyMeasurable (faceMean m i t F) :=
  StronglyMeasurable.integral_prod_left (f := part i t F) (part_meas hF ht i).stronglyMeasurable

omit [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant] in
lemma dual_mean (m : Measure G) [SFinite m] (i : Fin 4) (t : Four G → ℂ)
    (F : Family G) (u : Three G) :
    (∫ xy, dual i t F (xy,u) ∂m.prod m) = pair m i t F u := by
  rw [pair,faceMean,faceMean,← integral_conj,← integral_prod_mul]
  rfl

theorem pair_formula (hp : Star.Base m p) (hT : Phase T) (ht : Factor T i t) (hF : Masked p F) :
    Integrable (pair m i t F) (shared m) ∧
    mixed m T F = ∫ u, pair m i t F u ∂shared m := by
  have h := split_preserving m i
  have hm := dual_meas hF ht.1 i
  have hi : Integrable (dual i t F) ((m.prod m).prod (m.prod (m.prod m))) :=
    (h.integrable_comp hm.aestronglyMeasurable).mp (by
      rw [dual_identity ht]; exact integrand_integrable hT hp hF)
  constructor
  · have hh := hi.integral_prod_right
    simp_rw [dual_mean] at hh
    exact hh
  · rw [mixed,← dual_identity ht,Function.comp_def,← integral_map h.measurable.aemeasurable
        (hm.aestronglyMeasurable),h.map_eq,splitLaw,shared,integral_prod_symm _ hi]
    simp_rw [dual_mean]

#print axioms pair_formula

end Cyclic.Sharp.Reflect
end
