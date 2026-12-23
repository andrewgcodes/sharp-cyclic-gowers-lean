import U3LinkCoordinates
import U3Partners
import U3Gowers
import U3Descent
import U3CoordQuotient
import U3ControlInterval

/-!
# Logarithmic dimension in the cyclic U³ inverse theorem

The quotient metric on the product is the simultaneous chain metric
of `H.chain_formula`. Each of the d factors has the fixed group law
(s,t,z)(s',t',z') = (s+s',t+t',z+z'+ts') with the integer lattice.
-/
noncomputable section
namespace Cyclic.U3
open scoped BigOperators NNReal
set_option autoImplicit false

theorem prime_case : Analytic.Prime :=
  Analytic.prime (Denom.graph_theorem Lifts.graph_stage)
    (Predict.of_stage Lifts.frequency_stage) Guess.statement

theorem eighth_power {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    Gowers.U 3 f ^ 8 =
      𝔼 a, 𝔼 b, ‖𝔼 x, Gowers.delta b (Gowers.delta a f) x‖ ^ 2 := by
  rw [show 8 = (2:ℕ)^(2+1) from rfl,Gowers.U_succ (by decide : 0 < 2)]
  simp only [Gowers.U_succ (by decide : 0 < 1),Gowers.U_one,pow_one]

/-- Theorem 1.1. The integer C is chosen before all the input data. -/
theorem theorem_1_1 :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 3 f →
        ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ) ∧
          ∃ g : Fin d → H 1, (∀ i, (g i)^N ∈ H.lattice 1) ∧
            ∃ F : (Fin d → H.X₁) → ℂ, ∃ A L : ℝ≥0, A + L ≤ 1 ∧
              (∀ x, ‖F x‖ ≤ A) ∧ LipschitzWith L F ∧
              (δ/2)^C ≤ ‖𝔼 n, f n * F (fun i => QuotientGroup.mk ((g i)^n.val))‖ := by
  obtain ⟨C,hpos,h⟩ := upper_of_prime prime_case
  refine ⟨C,hpos,?_⟩
  intro N _ δ hδ hu f hf h3
  obtain ⟨D,hD,ht⟩ := h N δ hδ hu f hf h3
  obtain ⟨d,hd,hg⟩ := ht.standard
  exact ⟨d,(Nat.cast_le.mpr hd).trans hD,hg⟩

/-- The normalized interval norm uses zero extension to order 8N,
while the orbit in the conclusion has period N. -/
theorem interval :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Interval.U 3 f →
        ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ) ∧
          ∃ g : Fin d → H 1, (∀ i, (g i)^N ∈ H.lattice 1) ∧
            ∃ F : (Fin d → H.X₁) → ℂ, ∃ A L : ℝ≥0, A + L ≤ 1 ∧
              (∀ x, ‖F x‖ ≤ A) ∧ LipschitzWith L F ∧
              (δ/2)^C ≤ ‖𝔼 n, f n * F (fun i => QuotientGroup.mk ((g i)^n.val))‖ := by
  obtain ⟨C,hpos,h⟩ := interval_of_prime prime_case
  refine ⟨C,hpos,?_⟩
  intro N _ δ hδ hu f hf h3
  obtain ⟨D,hD,ht⟩ := h N δ hδ hu f hf h3
  obtain ⟨d,hd,hg⟩ := ht.standard
  exact ⟨d,(Nat.cast_le.mpr hd).trans hD,hg⟩

#print axioms prime_case
#print axioms eighth_power
#print axioms theorem_1_1
#print axioms interval
end Cyclic.U3
