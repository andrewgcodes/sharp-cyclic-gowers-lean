import SharpControlSegmentDimension
import SharpObstructionUniform
import SharpCoordFree
import SharpDescentObstruction

/-!
# Sharp log-square obstruction to correlation on nonperiodic segments

Given the uniformity threshold, one family of signals works for every
fixed height and Lipschitz budget and every fixed positive correlation.
The tested integer curves may vary with the prime and are unrestricted
at both endpoints.
-/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord
open scoped BigOperators ComplexConjugate NNReal
set_option autoImplicit false

theorem segment_sharp (δ : ℝ) (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ,
      (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], Odd p → δ ≤ Gowers.U 4 (f p)) ∧
      ∀ (M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η →
        ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, ∀ G : Model d, G.PresentationHeight M →
            ∀ g : ℤ → Vec d, G.Curve g → ∀ F : G.Space → ℂ,
              (∀ x, ‖F x‖ ≤ 1) → G.WordLipschitz L F →
                η ≤ ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ →
                  Real.logb 2 (2/δ) ^ 2 ≤ 25*d := by
  obtain ⟨r,hr,hlo,hhi⟩ := segment_scale hδ hu
  obtain ⟨u,hfree⟩ := free_cycles (model r)
  let f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ := fun p _ => signal r (u p)
  have hf : ∀ p [NeZero p], ∀ x, ‖f p x‖ = 1 := fun p _ x => phase_norm r ((u p).rep x)
  have hc : LinearCancel (dim r) f := (uniform_morphisms hr hfree).linear
  have hs := segment_cancel (fun p _ x => (hf p x).le) hc
  exact ⟨f,hf,fun p _ hp => hhi.trans (signal_lower hp (u p)),
    hs.lower hr hlo.le (by linarith)⟩

#print axioms segment_sharp
end Cyclic.Sharp.Obstruction
