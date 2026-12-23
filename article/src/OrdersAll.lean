import OrdersStatements
import OrdersMomentsCommonFaces
import OrdersProjection

/-!
# Inverse theorems for cyclic groups in every order

The first conclusion has a normalized readout. The second has
optimal dimension and a finite Lipschitz bound at each threshold.
Both give polynomial correlation and an orbit of least period N.
-/
noncomputable section
namespace Cyclic.Orders
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

namespace Agreement

theorem faces : FaceStep := fun he hk hprev => common_faces he hk hprev

theorem common (e k a b : ℕ) (hk : 1 ≤ k) : Common e k a b :=
  common_induct faces e k a b hk

theorem exact_list (e a b : ℕ) : Exact e a b :=
  lower_induct faces e a b

theorem sparse_real (k a b : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    SparseReal k a b :=
  sparse_of_face faces k a b hk ha hb

end Agreement

theorem agreement (r : ℕ) (hr : 1 ≤ r) : Fibre.Agreement r :=
  Agreement.to_agreement (Agreement.sparse_real _ _ r (by omega) le_rfl hr)

theorem all_orders (s : ℕ) (hs : 2 ≤ s) : Goal.Normalized s ∧ Goal.SharpDimension s :=
  inverse_outputs Agreement.faces s hs

theorem normalized (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ :=
  (all_orders s hs).1.explicit

theorem optimal (s : ℕ) (hs : 2 ≤ s) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧
          (∀ x, ‖F x‖ ≤ 1) ∧ LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ :=
  (all_orders s hs).2.explicit

theorem minimum_exponent (s : ℕ) (hs : 2 ≤ s) :
    IsLeast {e : ℝ | Goal.Attainable s e} ((s-2:ℕ):ℝ) :=
  Goal.least_exponent (all_orders s hs).2.1 (periodic_lower s hs)

theorem minimum_segment_exponent (s : ℕ) (hs : 2 ≤ s) :
    IsLeast {e : ℝ | Goal.CurveAttainable Goal.EitherHeight s e} ((s-2:ℕ):ℝ) :=
  Goal.least_curve_exponent hs (all_orders s hs).2.1

#print axioms Agreement.faces
#print axioms Agreement.common
#print axioms Agreement.exact_list
#print axioms agreement
#print axioms Agreement.sparse_real
#print axioms all_orders
#print axioms normalized
#print axioms optimal
#print axioms minimum_exponent
#print axioms minimum_segment_exponent
end Cyclic.Orders
end
