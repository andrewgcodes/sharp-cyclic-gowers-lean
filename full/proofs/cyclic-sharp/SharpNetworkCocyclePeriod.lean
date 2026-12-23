import SharpNetworkCocycle
import SharpLinkSignal
import SharpPartnersE2Defs

/-! The selected signal has the required period law, including at zeros
off the support coset. The scalar includes the constant part of the
passive phase. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord MeasureTheory Finset
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d s : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))
variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)} (l₀ : MidFreq G)

private lemma phase_recover {a b q : ℝ} {c t : ℂ} (h : Gowers.e (b - a) = c * t) :
    Gowers.e (q + a) = Gowers.e q * conj c * Gowers.e b * conj t := by
  calc
    Gowers.e (q + a) = Gowers.e q * Gowers.e b * conj (Gowers.e (b - a)) := by
      rw [← Gowers.e_neg,← Twist.phase_add,← Twist.phase_add]
      congr 1
      ring
    _ = _ := by rw [h,map_mul]; ring

theorem signal_cocycle {f : Regular.Readout G} {N : ℕ} (p : Packet G f χ U N)
    (i : Primitive (count G 1) s) (hT : Radical G χ p.span (realSpace i.K))
    (hi : i.K ≤ (Mrat G χ).ker) :
    ∃ (τ : Z s →+ Ext.Dual (M G χ)) (g : Ext.Dual (M G χ) →+ Z s),
      Measurable g ∧ Function.Surjective g ∧ (∀ ξ, g ξ = i.dual ξ.label) ∧
      (∀ n, g (τ n) = (-skewMatrix G χ p.origin i hi) *ᵥ n) ∧
      Lifted.E2.Period (M G χ) p.signal i (gaugeForm G χ U p.origin) τ := by
  obtain ⟨τ,g,hm,hs,hg,hτ,hphase⟩ := dual_cocycle G χ U p i hT hi
  refine ⟨τ,g,hm,hs,hg,hτ,?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := hphase n
  have hz : realZ (i.iz n) ∈ realSpace i.K := by
    rw [← i.cast]
    exact Cocycle.in_torus G i _
  have hv : shiftVector G χ (i.iz n) = (i.re (realZ n),0) := by
    rw [shiftVector,i.cast,primitive_period G χ i hi n]
  refine ⟨Gowers.e (q G χ (realZ (i.iz n))) * conj c,by simp [hc],?_⟩
  intro x
  change p.signal (x + (i.re (realZ n),0)) = _
  rw [← hv,p.signal_shift]
  by_cases hx : x ∈ p.kept
  · have hl := p.kept_coset hx
    rw [Cocycle.phase_law G χ U p.origin hT hz hl,← i.cast]
    exact congrArg (fun r => r * p.signal x) (phase_recover (he x hl))
  · rw [show p.signal x = 0 from Set.indicator_of_notMem hx _,mul_zero,mul_zero]

#print axioms signal_cocycle
end Cyclic.Sharp.Vertical
end
