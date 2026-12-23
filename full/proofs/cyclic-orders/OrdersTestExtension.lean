import OrdersTestReduce

/-! Uniform character extension on integer graphs. Both
growth and coherence are checked only at the indicated walk
length with a single padding label. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
variable [Fintype I] [Nonempty W]

def signal [NeZero M] (v : Grid M m) : Signal m where
  toFun x := phase x v
  at_zero := by simp
  on_add x y := Sharp.phase_add_left _ _ _
  unit x := by simp

set_option maxHeartbeats 1000000 in
theorem extend {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hd : 1 ≤ d)
    (hd' : 64*((J+2:ℕ):ℝ) ≤ (d:ℝ)*δ^2)
    (A : I → Z m) (f : I → ℂ) (hf : ∀ i, ‖f i‖ = 1) (o : I) (ha : A o = 0) (ho : f o = 1)
    (z : W → I) (hi : Function.Injective (A ∘ z))
    (he : Aligned (position (n:=d*(J+2)) (A ∘ z) A) (weight (f ∘ z) f))
    (hs : (visits (d*(J+2)) (A ∘ z) A).card ≤ 2^J * Fintype.card W) :
    ∃ v : Signal m, ∀ i, v.err (A i) (f i) ≤ (2+((J+2:ℕ):ℝ))*(2*δ)+δ := by
  let _ : NeZero (J+2) := ⟨by omega⟩
  apply uniform (J:=J) A f z o hf hi hδ (by omega)
  · intro a
    let s := attach o (mixed z a)
    obtain ⟨M,hM,v,h₁,h₂⟩ := previous hδ hd hd' A f hf o ha ho z a hi
      (aligned_subsample _ _ _ _ _ he s)
      ((card_le_card (sample_le _ _ _ s)).trans hs)
    exact ⟨signal v,h₁,h₂⟩
  intro a
  exact (card_le_card (binary_le _ _ o ha a (Nat.le_mul_of_pos_left _ hd))).trans hs

#print axioms extend
end Cyclic.Orders.Joint.Test
end
