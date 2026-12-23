import SharpDefs

noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

/-- Weighted additive quadruples with integer labels. The four bounds
are pointwise because any three labels determine the fourth. -/
def Weighted : Prop :=
  ∃ C : ℕ, ∀ {ι : Type} [Fintype ι] {d n : ℕ}, 2 ≤ n →
    ∀ (lab : ι → Z d) (w : ι → ℝ) (ν : ι → ι → ι → ι → ℝ),
      Function.Injective lab → (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ 1 →
      (∀ i j k l, 0 ≤ ν i j k l) →
      (∀ i j k l, 0 < ν i j k l → lab i - lab j - lab k + lab l = 0) →
      eps n ≤ (∑ i, ∑ j, ∑ k, ∑ l, ν i j k l) →
      (∀ i j k l, ν i j k l ≤ w j * w k * w l) →
      (∀ i j k l, ν i j k l ≤ w i * w k * w l) →
      (∀ i j k l, ν i j k l ≤ w i * w j * w l) →
      (∀ i j k l, ν i j k l ≤ w i * w j * w k) →
      ∃ W ⊆ univ.image lab, rank W ≤ C*n ∧
        eps (C*n) ≤ ∑ i, if lab i ∈ W then w i else 0

end Cyclic.Sharp
end
