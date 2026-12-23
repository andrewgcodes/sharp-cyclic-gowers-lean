import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! §3 of the sharp cyclic U³ bound. Coordinate widths for an integral
submodule, uniform over all positive integer dilations of the box. -/
noncomputable section
namespace Cyclic.U3.Short
open Module
set_option autoImplicit false

def Widths : Prop :=
  ∀ {ι : Type} [Fintype ι] (Λ : Submodule ℤ (ι → ℤ)) (R : ℝ), 0 < R →
    ∃ (b : Basis (Fin (finrank ℤ Λ)) ℤ Λ) (W : Fin (finrank ℤ Λ) → ℕ),
      (∀ i, 0 < W i) ∧
      (∏ i, (1 + W i)) ≤ 2^(8*(finrank ℤ Λ)^2) *
        Set.ncard {x : ι → ℤ | x ∈ Λ ∧ ∀ j, |(x j : ℝ)| ≤ R} ∧
      ∀ m : ℕ, 0 < m → ∀ x : Λ, (∀ j, |(x.val j : ℝ)| ≤ (m : ℝ) * R) →
        ∀ i, (b.repr x i).natAbs ≤ m * W i

end Cyclic.U3.Short
end
