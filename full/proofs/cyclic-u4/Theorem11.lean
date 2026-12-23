import CyclicInverse
import CoordRealize
import LinkBasis

/-!
# Theorem 1.1 on the compact Lie quotient

The same orbit and readout work for the two metrics. The geometric
certificate `Model.Realized` records the Lie group, filtration, lattice,
basis and both height assertions, all for this one coordinate model.
-/
noncomputable section
namespace Cyclic
open Coord
open scoped NNReal BigOperators
set_option autoImplicit false

theorem fourth_power {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    Gowers.U 4 f ^ 16 =
      𝔼 a, 𝔼 b, 𝔼 c, ‖𝔼 x, Gowers.delta c (Gowers.delta b (Gowers.delta a f)) x‖ ^ 2 := by
  rw [show 16 = (2:ℕ)^(3+1) from rfl, Gowers.U_succ (by decide : 0 < 3)]
  simp only [Gowers.U_succ (by decide : 0 < 2),Gowers.U_succ (by decide : 0 < 1),
    Gowers.U_one,pow_one]

theorem theorem_1_1 :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
        ∃ d : ℕ, (d : ℝ) ≤ C * (Real.logb 2 (2/δ))^C ∧
          ∃ G : Coord.Model d, G.Realized ∧
            ∃ g : G.Point, g ^ N ∈ G.lattice ∧
              ∃ F : G.Space → ℂ, ∃ A L : ℝ≥0, A + L ≤ 1 ∧
                (∀ x, ‖F x‖ ≤ A) ∧ LipschitzWith L F ∧ G.WordLipschitz L F ∧
                (δ/2)^C ≤ ‖𝔼 n, f n * F (QuotientGroup.mk (g ^ n.val))‖ := by
  obtain ⟨C,h⟩ := inverse
  refine ⟨C+1,by omega,?_⟩
  intro N _ δ hδ hu f hf h4
  obtain ⟨D,hd,ht⟩ := h N δ hδ hu f hf h4
  obtain ⟨d,hD,G,hG,g,hg,F,A,L,h1,h2,h3,h4',hc⟩ := ht.realize_both
  refine ⟨d,?_,G,hG,g,hg,F,A,L,h1,h2,h3,h4',?_⟩
  · have hl := (Control.Period.choose_scale hδ hu).1
    apply ((Nat.cast_le.mpr hD).trans hd).trans
    exact mul_le_mul (Nat.cast_le.mpr (Nat.le_succ _)) (pow_le_pow_right₀ hl (Nat.le_succ _))
      (pow_nonneg (zero_le_one.trans hl) _) (Nat.cast_nonneg _)
  · exact (pow_le_pow_of_le_one (by positivity) (by linarith : δ/2 ≤ 1) (Nat.le_succ C)).trans hc

#print axioms fourth_power
#print axioms theorem_1_1
end Cyclic
