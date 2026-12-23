import SharpPartnersBridgePhase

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

variable {J : Signal.Integrand G} {B : Set G}
  {Φ : Param G → ℂ}

def link (J : Signal.Integrand G) (B : Set G) (u : (G × G) × Three G) :=
  {x | x ∈ B ∧ x+u.2.2.2 ∈ B}.indicator (J u.2.2.2 (u.2.1,u.2.2.1)) u.1.1 *
    conj (J u.2.2.2 (u.2.1,u.2.2.1) u.1.2)

omit [MeasurableNeg G] [SFinite m] [m.IsAddLeftInvariant] in
lemma link_measurable (h : Signal.Frame m f J) (hB : MeasurableSet B) :
    Measurable (link J B) := by
  have h₁ (v : (G × G) × Three G → G) (hv : Measurable v) :
      Measurable (fun u => J u.2.2.2 (u.2.1,u.2.2.1) (v u)) :=
    h.joint.comp (show Measurable
      (fun u : (G × G) × Three G => ((u.2.2.2,u.2.1,u.2.2.1),v u)) by fun_prop)
  let s := {u : (G × G) × Three G | u.1.1 ∈ B ∧ u.1.1 + u.2.2.2 ∈ B}
  have hs : MeasurableSet s := ((measurable_fst.comp measurable_fst) hB).inter
    (((measurable_fst.comp measurable_fst).add
      (measurable_snd.comp (measurable_snd.comp measurable_snd))) hB)
  exact ((h₁ (fun u => u.1.1) (by fun_prop)).indicator hs).mul
    (Complex.continuous_conj.measurable.comp (h₁ (fun u => u.1.2) (by fun_prop)))

omit [MeasurableNeg G] [m.IsAddLeftInvariant] in
lemma link_mean (hB : MeasurableSet B) (J : Signal.Integrand G) (m : Measure G) [SFinite m]
    (u : Three G) :
    (∫ xy, link J B (xy,u) ∂m.prod m) =
      Signal.SB m J B u.2.2 (u.1,u.2.1) * conj (Signal.S m J u.2.2 (u.1,u.2.1)) := by
  have hs : MeasurableSet {x | x ∈ B ∧ x+u.2.2 ∈ B} :=
    hB.inter ((measurable_id.add measurable_const) hB)
  rw [Signal.SB,Signal.S,← integral_indicator hs,← integral_conj,← integral_prod_mul]
  rfl

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma link_eq (B : Set G)
    (he : ∀ x h k z a, Φ (x,h,k,z,a) = J z (h,k) x * conj (J z (h,k) (x+a))) :
    link J B ∘ split 3 = (edge B 2).indicator Φ := by
  funext u
  rcases u with ⟨x,h,k,z,a⟩
  change {y | y ∈ B ∧ y+z ∈ B}.indicator (J z (h,k)) x *
    conj (J z (h,k) (x+a)) = _
  rw [Set.indicator_apply,Set.indicator_apply,he]
  by_cases hx : x ∈ {y | y ∈ B ∧ y+z ∈ B}
  · rw [if_pos hx,if_pos (show (x,h,k,z,a) ∈ edge B 2 from hx)]
  · rw [if_neg hx,if_neg (show (x,h,k,z,a) ∉ edge B 2 from hx),zero_mul]

omit [MeasurableNeg G] in
theorem pairing_shared (h : Signal.Frame m f J) (hB : MeasurableSet B)
    (hi : Integrable Φ (law m))
    (he : ∀ x h k z a, Φ (x,h,k,z,a) = J z (h,k) x * conj (J z (h,k) (x+a))) :
    (∫ u in edge B 2, Φ u ∂law m) = ∫ u : Three G, Signal.SB m J B u.2.2 (u.1,u.2.1) *
      conj (Signal.S m J u.2.2 (u.1,u.2.1)) ∂shared m := by
  have hs := split_preserving m 3
  have hm := link_measurable h hB
  have hmeas := measurable_edge hB 2
  have h₁ : Integrable (link J B) ((m.prod m).prod (m.prod (m.prod m))) :=
    (hs.integrable_comp hm.aestronglyMeasurable).mp
      ((link_eq B he).symm ▸ (hi.indicator hmeas))
  rw [← integral_indicator hmeas,← link_eq B he,Function.comp_def,
    ← integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable,hs.map_eq,
    splitLaw,shared,integral_prod_symm _ h₁]
  simp_rw [link_mean hB]

#print axioms pairing_shared

end Cyclic.Sharp.Reflect
end
