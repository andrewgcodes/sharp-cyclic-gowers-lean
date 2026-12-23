import SharpPartnersMeasureHaar
import SharpPartnersMeasureMap
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false

variable {X : Type} [MeasurableSpace X]

/-- Domination by two densities implies domination by their pointwise
minimum. The proof partitions the test set where each density is smaller. -/
lemma dominated_min {ρ μ : Measure X} {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (h₁ : ρ ≤ μ.withDensity f)
    (h₂ : ρ ≤ μ.withDensity g) : ρ ≤ μ.withDensity (fun x => min (f x) (g x)) := by
  let A := {x | f x ≤ g x}
  have ha : MeasurableSet A := measurableSet_le hf hg
  apply Measure.le_iff.mpr
  intro S hs
  rw [← measure_inter_add_sdiff S ha,← measure_inter_add_sdiff
    (μ := μ.withDensity (fun x => min (f x) (g x))) S ha]
  apply add_le_add
  · apply (h₁ _).trans_eq
    rw [withDensity_apply _ (hs.inter ha),withDensity_apply _ (hs.inter ha)]
    exact setLIntegral_congr_fun (hs.inter ha) fun x hx => (min_eq_left hx.2).symm
  · apply (h₂ _).trans_eq
    rw [withDensity_apply _ (hs.diff ha),withDensity_apply _ (hs.diff ha)]
    apply setLIntegral_congr_fun (hs.diff ha)
    intro x hx
    exact (min_eq_right (le_of_not_ge hx.2)).symm

lemma density_map_inv {f u : X → X} {m : Measure X} {p : X → ℝ≥0∞}
    (hf : MeasurePreserving f m m) (hu : Measurable u)
    (h : Function.LeftInverse u f) (hp : Measurable p) :
    (m.withDensity p).map u = m.withDensity (fun x => p (f x)) := by
  apply Measure.ext
  intro S hs
  rw [Measure.map_apply hu hs,withDensity_apply _ (hu hs),withDensity_apply _ hs,
    ← lintegral_indicator (hu hs),← lintegral_indicator hs,
    ← hf.lintegral_comp (hp.indicator (hu hs))]
  apply lintegral_congr
  intro x
  simp only [Set.indicator,Set.mem_preimage,h x]

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] {ν : Measure (Four G)}

lemma dominate_from {f : Four G → Three G} (u : Three G → Three G)
    {m : Measure (Three G)} {p : Three G → ℝ≥0∞}
    (hp : Measurable p) (hf : Measurable f) (hu : Measurable u)
    (hpres : MeasurePreserving (f ∘ complete4) m m)
    (h : ∀ z : Four G, z.1 - z.2.1 - z.2.2.1 + z.2.2.2 = 0 → u (f z) = omit4 z)
    (hs : ∀ᵐ z ∂ν, z.1 - z.2.1 - z.2.2.1 + z.2.2.2 = 0)
    (hdom : ν.map f ≤ m.withDensity p) :
    ν.map omit4 ≤ m.withDensity (fun z => p (f (complete4 z))) := by
  have hinv : Function.LeftInverse u (f ∘ complete4) := by
    intro z
    exact h (complete4 z) (by simp only [complete4]; abel)
  have heq : ν.map omit4 = (ν.map f).map u := by
    rw [Measure.map_map hu hf]
    exact Measure.map_congr (hs.mono (fun z hz => (h z hz).symm))
  rw [heq]
  exact (Measure.map_mono hdom hu).trans_eq (density_map_inv hpres hu hinv hp)

#print axioms dominated_min
#print axioms dominate_from


def tensor3 (p : G → ℝ≥0∞) (u : Three G) :=
  p u.1 * (p u.2.1 * p u.2.2)

def envelope (p : G → ℝ≥0∞) (z : Three G) :=
  min (min (tensor3 p (omit1 (complete4 z))) (tensor3 p (omit2 (complete4 z))))
      (min (tensor3 p (omit3 (complete4 z))) (tensor3 p z))

variable [MeasurableAdd₂ G] [MeasurableNeg G] {μ m : Measure G} {n : ℕ}
  [SFinite m] [m.IsAddLeftInvariant] [m.IsNegInvariant]

/-- Put all four triple-product bounds into a common coordinate system.
This works with any sigma-finite translation- and negation-invariant law. -/
theorem Coupling.envelope (h : Coupling μ ν n) {p : G → ℝ≥0∞}
    (hp : Measurable p) (hm : μ ≤ m.withDensity p) :
    ν.map omit4 ≤ (m.prod (m.prod m)).withDensity (Euclid.envelope p) := by
  have ht : Measurable (tensor3 p) := by unfold tensor3; fun_prop
  have hd : μ.prod (μ.prod μ) ≤ (m.prod (m.prod m)).withDensity (tensor3 p) := by
    have hh := Measure.prod_mono hm (Measure.prod_mono hm hm)
    rw [prod_withDensity hp hp,prod_withDensity hp (by fun_prop)] at hh
    exact hh
  have h₁ := dominate_from (fun z : Three G => (z.1+z.2.1-z.2.2,z.1,z.2.1))
    ht measurable_omit1 (by fun_prop) (omit1_preserving m) (by
      rintro ⟨x,y,z,w⟩ he
      simp only [omit1,omit4,Prod.mk.injEq,and_true]
      change x-y-z+w = 0 at he
      rw [show y+z-w = x-(x-y-z+w) by abel,he,sub_zero])
    h.support (h.marginal1.trans hd)
  have h₂ := dominate_from (fun z : Three G => (z.1,z.1-z.2.1+z.2.2,z.2.1))
    ht measurable_omit2 (by fun_prop) (omit2_preserving m) (by
      rintro ⟨x,y,z,w⟩ he
      simp only [omit2,omit4,Prod.mk.injEq,true_and,and_true]
      change x-y-z+w = 0 at he
      rw [show x-z+w = x-y-z+w+y by abel,he,zero_add])
    h.support (h.marginal2.trans hd)
  have h₃ := dominate_from (fun z : Three G => (z.1,z.2.1,z.1-z.2.1+z.2.2))
    ht measurable_omit3 (by fun_prop) (omit3_preserving m) (by
      rintro ⟨x,y,z,w⟩ he
      simp only [omit3,omit4,Prod.mk.injEq,true_and]
      change x-y-z+w = 0 at he
      rw [show x-y+w = x-y-z+w+z by abel,he,zero_add])
    h.support (h.marginal3.trans hd)
  have h₄ := h.marginal4.trans hd
  exact dominated_min (by fun_prop) (by fun_prop)
    (dominated_min (by fun_prop) (by fun_prop) h₁ h₂)
    (dominated_min (by fun_prop) ht h₃ h₄)

#print axioms Coupling.envelope

end Cyclic.Sharp.Euclid
end
