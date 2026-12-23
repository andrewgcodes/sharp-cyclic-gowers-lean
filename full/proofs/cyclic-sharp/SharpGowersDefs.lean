import SharpDefs

/-! The two analytic selection steps for the sharp grid theorem. -/
noncomputable section
namespace Cyclic.Sharp.Select
open Finset Counting
open scoped BigOperators Pointwise ComplexConjugate
set_option autoImplicit false


def Second : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p d : ℕ} [NeZero p], 2 ≤ n →
    ∀ (S : Finset (Z d)) (c : Poly d), clear p S →
    (∀ x, ‖synth p S c x‖ ≤ 1) → eps n ≤ Gowers.U 4 (synth p S c) →
    ∃ X ⊆ diff (diff S), rank X ≤ C*n^2 ∧ ∀ A : Endo p d, kills A X →
      eps (C*n) ≤ 𝔼 z, Gowers.U 2 (Gowers.delta (A z) (synth p S c)) ^ 4

def First : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p d : ℕ} [NeZero p], 2 ≤ n →
    ∀ (S : Finset (Z d)) (c : Poly d), clear p S →
    (∀ x, ‖synth p S c x‖ ≤ 1) → ∀ A : Endo p d,
    eps n ≤ (𝔼 z, Gowers.U 2 (Gowers.delta (A z) (synth p S c)) ^ 4) →
    ∃ Y ⊆ diff S, rank Y ≤ C*n ∧ ∀ B : Endo p d, kills (A.comp B) Y →
      eps (C*n) ≤ energy A B (synth p S c)

end Cyclic.Sharp.Select
