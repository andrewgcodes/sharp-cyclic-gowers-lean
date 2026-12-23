import OrdersGowersLowerProduct
import OrdersGowersLowerReduce
import OrdersGowersLowerDichotomy

/-! Mixed cancellation at arbitrary finite step. One free family on the
target works for every smaller competitor, at any fixed step. Each
fixed choice of models and continuous readouts gives a prime threshold
uniform over all competitor cycles. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {d e m r : ℕ} {G : Model d}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p}
variable {F : (model m r).Readout}

theorem mixed_source (hm : 1 ≤ m) (hr : 1 ≤ r) (hu : Free u) (hf : Pure m r F)
    (J : Model e) (he : e < dim m r) (B : J.Readout) {ε : ℝ} (hε : 0 < ε) (G : Model d) :
    Joining.uniform u F B ε G :=
  Joining.descend hu hf hε B (fun π ψ hπ hψ => dichotomy hm hr π ψ hπ hψ he) G

theorem mixed_hom (hm : 1 ≤ m) (hr : 1 ≤ r) (hu : Free u) (hf : Pure m r F)
    (J : Model e) (he : e < dim m r) (B : J.Readout) {ε : ℝ} (hε : 0 < ε)
    (π : G.Hom (model m r)) (ψ : G.Hom J) (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p,
      (∀ n, (model m r).EquivMod (π.toFun (g.path n)) ((u p).path n)) →
      ‖𝔼 x, F ((model m r).project ((u p).rep x)) * conj (B (J.project (ψ.toFun (g.rep x))))‖ ≤ ε :=
  mixed_source hm hr hu hf J he B hε G π ψ hπ hψ

theorem mixed_small (hm : 1 ≤ m) (hr : 1 ≤ r) (hu : Free u) (hf : Pure m r F)
    (J : Model e) (he : e < dim m r) (B : J.Readout) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ h : Cycle J p,
      ‖𝔼 x, F ((model m r).project ((u p).rep x)) * conj (B (J.project (h.rep x)))‖ ≤ ε :=
  Joining.from_product (mixed_source hm hr hu hf J he B hε _)

#print axioms mixed_hom
#print axioms mixed_small
end Cyclic.Orders.Nil.Lower
end
