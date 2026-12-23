import SharpGowersObstructionProduct
import SharpGowersObstructionReduce
import SharpNetworkDichotomy

/-! Uniform cancellation for the same free sequence against every cycle
on each fixed model of strictly smaller dimension. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {d r e : ℕ} {G : Model d}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}
variable {F : Regular.Readout (model r)}

theorem mixed_source (hr : 0 < r) (hu : Free u) (hf : Pure r F) (J : Model e)
    (he : e < dim r) (B : Regular.Readout J) {ε : ℝ} (hε : 0 < ε) (G : Model d) :
    Joining.uniform u F B ε G :=
  Joining.descend hu hf hε B (fun π ψ hπ hψ => dichotomy hr π ψ hπ hψ he) G

theorem mixed_hom (hr : 0 < r) (hu : Free u) (hf : Pure r F) (J : Model e)
    (he : e < dim r) (B : Regular.Readout J) {ε : ℝ} (hε : 0 < ε)
    (π : G.Hom (model r)) (ψ : G.Hom J) (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p,
      (∀ n, (model r).EquivMod (π.toFun (g.path n)) ((u p).path n)) →
      ‖𝔼 x, F ((model r).project ((u p).rep x)) * conj (B (J.project (ψ.toFun (g.rep x))))‖ ≤ ε :=
  mixed_source hr hu hf J he B hε G π ψ hπ hψ

theorem mixed_small (hr : 0 < r) (hu : Free u) (hf : Pure r F) (J : Model e)
    (he : e < dim r) (B : Regular.Readout J) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ h : Cycle J p,
      ‖𝔼 x, F ((model r).project ((u p).rep x)) * conj (B (J.project (h.rep x)))‖ ≤ ε :=
  Joining.from_product (mixed_source hr hu hf J he B hε _)

#print axioms mixed_hom
#print axioms mixed_small
end Cyclic.Sharp.Obstruction
end
