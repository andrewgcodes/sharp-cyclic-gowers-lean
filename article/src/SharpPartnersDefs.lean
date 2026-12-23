import SharpDefs

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.Sharp.Partners
set_option autoImplicit false

/-- Capture of the projected frequency labels in the final fibre argument. -/
def Fibre : Prop := ∃ C : ℕ, ∀ {n p d : ℕ} [NeZero p], 2 ≤ n →
  ∀ (S : Finset (Z d)) (c : Poly d) (A B : Endo p d) (T : Z d →+ Z d),
    (∀ x, ‖synth p S c x‖ ≤ 1) → clear p S →
    (∀ k x, phase k (A (B x)) = phase (T k) x) →
    honest p ((diff (diff S)).image T) → eps n ≤ energy A B (synth p S c) →
    ∃ W : Finset (Z d), rank W ≤ C*n ∧ eps (C*n) ≤ mass c (S.filter fun k => T k ∈ W)

end Cyclic.Sharp.Partners
end
