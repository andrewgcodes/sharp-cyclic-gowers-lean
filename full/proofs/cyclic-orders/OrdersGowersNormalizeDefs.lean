import OrdersGoals
import OrdersNormalizeDefs
import OrdersFibreInverse
import OrdersControlQuantDefs
import OrdersPeel

/-! Preserve the full return-time condition while going from a test at
bit budget B to a normalized readout on the realized quotient. -/
noncomputable section
namespace Cyclic.Orders.Normalization
open Nil
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false
variable {N : ℕ} [NeZero N]

def Tracked (k B : ℕ) (g : ZMod N → ℂ) : Prop :=
  ∃ d ≤ B, ∃ G : Model d, G.step = k ∧ G.ChartBound ((2:ℝ)^B) ∧
    ∃ u, G.Linear N u ∧ (∀ i : ℕ, 0 < i → i < N → ¬ integral (G.pow u i)) ∧
      ∃ F, G.Decoder 1 ((2:ℝ)^B) F ∧ ∀ x, F (G.orbit u x) = g x

def Output (k D : ℕ) (f : ZMod N → ℂ) (η : ℝ) : Prop :=
  ∃ d ≤ D, ∃ G : Model d, G.step = k ∧ G.Realized ∧
    ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
      ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
        (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          η ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖

theorem Tracked.mono {k B C : ℕ} {g : ZMod N → ℂ} (h : Tracked k B g) (hle : B ≤ C) :
    Tracked k C g := by
  obtain ⟨d,hd,G,hk,hG,u,hu,hret,F,hF,hx⟩ := h
  have hc : (2:ℝ)^B ≤ 2^C := pow_le_pow_right₀ (by norm_num) hle
  exact ⟨d,hd.trans hle,G,hk,hG.mono hc,u,hu,hret,F,Transfer.weaken hF hc,hx⟩

end Cyclic.Orders.Normalization
end
