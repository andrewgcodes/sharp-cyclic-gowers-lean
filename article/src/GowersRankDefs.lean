import CubeHierarchy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Interface to the radial position theorem and the directness conclusion. -/
noncomputable section
open Finset Module
open scoped BigOperators RealInnerProductSpace InnerProductSpace
namespace Cyclic.Gowers.Rank
open Counting
set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type} [AddCommGroup H] [Fintype H]

def Radial : Prop :=
  ∀ {ι E : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : ι → Submodule ℝ E) {α β : ℝ}, 0 ≤ α → α < β →
    (∀ U : Submodule ℝ E, (𝔼 i, (finrank ℝ ↥(V i ⊓ U) : ℝ)) ≤ α * finrank ℝ U) →
    ∃ T : E ≃ₗ[ℝ] E, ∀ x : E, (𝔼 i, ‖((V i).map T.toLinearMap).starProjection x‖^2)
      ≤ β * ‖x‖^2

def Direct (A B C W : Submodule ℝ E) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, ∀ w ∈ C, u + v + w ∈ W → u ∈ W ∧ v ∈ W ∧ w ∈ W

def Result (U : H → Submodule ℝ E) (d : ℕ) : Prop :=
  ∃ W : Submodule ℝ E, finrank ℝ W ≤ 100000*(1+d)^2 ∧
    (99:ℝ)/100 * size H^2 ≤ num (fun z : H × H => Direct (U z.1) (U z.2) (U (z.1+z.2)) W)

end Cyclic.Gowers.Rank
