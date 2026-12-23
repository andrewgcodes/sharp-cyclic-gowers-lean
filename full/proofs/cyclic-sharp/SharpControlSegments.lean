import SharpControlSegmentLift

/-!
# From periodic competitors to unrestricted polynomial segments

The prime threshold can depend on the requested accuracy and the fixed
decoder and presentation bounds. It is uniform over all the competitors.
The exact dimension condition uses one plus the sum of the weights.
-/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord
open scoped BigOperators ComplexConjugate
set_option autoImplicit false

def LinearCancel (D : ℕ) (f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ) : Prop :=
  ∀ (M : ℕ) (L ε : ℝ), 1 ≤ M → 0 ≤ L → 0 < ε →
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ d, d < D → ∀ G : Model d, G.PresentationHeight M →
        ∀ g, G.Linear p g → ∀ F, G.Decoder 1 L F →
          ‖𝔼 x, f p x * conj (F (G.orbit g x))‖ ≤ ε

def WeightedCancel (D : ℕ) (f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ) : Prop :=
  ∀ (M : ℕ) (L ε : ℝ), 1 ≤ M → 0 ≤ L → 0 < ε →
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ d, ∀ G : Model d, 1 + Balance.cost G < D → G.PresentationHeight M →
        ∀ g, G.Curve g → ∀ F, G.Decoder 1 L F →
          ‖𝔼 x, f p x * conj (F (g x.val))‖ ≤ ε

def SegmentCancel (D : ℕ) (f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ) : Prop :=
  ∀ (M : ℕ) (L ε : ℝ), 1 ≤ M → 0 ≤ L → 0 < ε →
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ d, 1 + 3*d < D → ∀ G : Model d, G.PresentationHeight M →
        ∀ g, G.Curve g → ∀ F, G.Decoder 1 L F →
          ‖𝔼 x, f p x * conj (F (g x.val))‖ ≤ ε

variable {D : ℕ} {f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ}

theorem weighted_cancel (hf : ∀ p [NeZero p], ∀ x, ‖f p x‖ ≤ 1) (hc : LinearCancel D f) :
    WeightedCancel D f := by
  intro M L ε hM hL he
  let B := 8/ε
  have hB : 0 < B := by unfold B;positivity
  obtain ⟨P,hP⟩ := hc M (segmentBudget D M L B) (ε/2) hM
    (segmentBudget_nonneg _ _ hL hB.le) (half_pos he)
  refine ⟨max P ⌈B⌉₊,?_⟩
  intro p _ hp hlt d G hd hG g hg F hF
  have hBp : B ≤ p := (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_of_max_le_right hlt))
  refine (segment_bound hd hM hG hL hB hBp hg hF (hf p) (hP p hp (le_of_max_le_left hlt))).trans ?_
  unfold B
  rw [div_div_eq_mul_div]
  exact le_of_eq (by ring)

theorem segment_cancel (hf : ∀ p [NeZero p], ∀ x, ‖f p x‖ ≤ 1) (hc : LinearCancel D f) :
    SegmentCancel D f := by
  intro M L ε hM hL he
  obtain ⟨P,hP⟩ := weighted_cancel hf hc M L ε hM hL he
  refine ⟨P,?_⟩
  intro p _ hp hlt d hd G
  have hb := Control.Period.dim_bound G
  rw [Control.Period.dim_eq] at hb
  exact hP p hp hlt d G (hb.trans_lt hd)

#print axioms weighted_cancel
#print axioms segment_cancel
end Cyclic.Sharp.Obstruction
