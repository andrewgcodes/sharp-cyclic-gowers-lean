import SharpGowersClockProduct
import SharpDenomClock
import SharpPartnersClockJoin

/-! Cancellation against an observable on a suspension, with the
dimension tested on the original model. The same free sequence works
for all smaller dimensions and all fixed local tests. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance
open Control.Period (H)
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {d r e : ℕ} {G : Model d}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}
variable {F : Regular.Readout (model r)}

theorem clock_mixed_source (hr : 0 < r) (hu : JointFree u) (hf : Pure r F)
    (J : Model e) (he : e < dim r) (B : Regular.Readout (H J)) (hB : LocalTest J B)
    {ε : ℝ} (hε : 0 < ε) (G : Model d) : Joining.clockUniform u F B ε G := by
  apply Joining.clock_descend hu _ hε G
  intro a K π ψ hπ hψ hs
  exact Joining.mixed_clock_zero hf hB hπ hψ (clock_center hr π ψ hπ hψ he hs)

theorem clock_mixed_hom (hr : 0 < r) (hu : JointFree u) (hf : Pure r F)
    (J : Model e) (he : e < dim r) (B : Regular.Readout (H J)) (hB : LocalTest J B)
    {ε : ℝ} (hε : 0 < ε) (π : G.Hom (model r)) (ψ : G.Hom (H J))
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p,
      (∃ z : ℤ, tick J (ψ.toFun (g.path 1)) = 1 / (p:ℝ) + z) →
      (∀ n, (model r).EquivMod (π.toFun (g.path n)) ((u p).path n)) →
      ‖𝔼 x, F ((model r).project ((u p).rep x)) *
        conj (B ((H J).project (ψ.toFun (g.rep x))))‖ ≤ ε :=
  clock_mixed_source hr hu hf J he B hB hε G π ψ hπ hψ

theorem clock_mixed_small (hr : 0 < r) (hu : JointFree u) (hf : Pure r F)
    (J : Model e) (he : e < dim r) (B : Regular.Readout (H J)) (hB : LocalTest J B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ h : Cycle (H J) p, Ticking J h →
      ‖𝔼 x, F ((model r).project ((u p).rep x)) *
        conj (B ((H J).project (h.rep x)))‖ ≤ ε :=
  Joining.clock_product (clock_mixed_source hr hu hf J he B hB hε _)

#print axioms clock_mixed_hom
#print axioms clock_mixed_small
end Cyclic.Sharp.Obstruction
end
