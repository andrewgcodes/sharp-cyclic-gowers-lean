import OrdersCrossingPairing

/-! The correlation may be averaged over all
other labels. Jensen's inequality keeps its sixteenth
power while retaining that same law in the conclusion. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable (g : ZMod p → ZMod p → ℂ)
open Cyclic.Orders.Flag.Shift (pair pair_hat)


theorem averaged_joint {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (u : Ω → ZMod p → ℂ) (V : Ω → ZMod p → ZMod p → ℂ)
    (hu : ∀ a, Bdd (u a)) (hv : ∀ a t, Bdd (V a t))
    {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ (𝔼 a, correlation (u a) (V a)).re) :
    η^16 ≤ 𝔼 a, jointEnergy (u a) (V a) := by
  have h := (hc.trans (Complex.re_le_norm _)).trans (RCLike.norm_expect_le (K:=ℂ))
  refine (pow_le_pow_left₀ hη h 16).trans ?_
  refine (expect_power (fun a => ‖correlation (u a) (V a)‖) (fun _ => norm_nonneg _)
    (by decide : 0 < 16)).trans ?_
  exact expect_le_expect fun a _ => correlation_joint _ _ (hu a) (hv a)

#print axioms averaged_joint

end Cyclic.Orders.Joint.Crossing
end
