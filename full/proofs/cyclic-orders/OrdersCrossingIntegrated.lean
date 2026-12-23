import OrdersCrossingDraw

/-! Integrate against the original derivative Fourier
mass before fixing any random parameter. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}


theorem integrated_gain [Nonempty I] [NeZero T] [NeZero N]
    (h : Tuning p (Fintype.card (I × I)) T N B α δ ε)
    (ha : ∀ i x, Bdd (A i x)) (hc : ∀ y, budget (c y)) :
    hitMass f (blend A c) α * seedGain T δ ≤
      𝔼 d, rowEnergy f (regressed A c T N B d) := by
  unfold hitMass rowEnergy
  rw [expect_mul]
  conv_rhs => rw [expect_comm]
  refine expect_le_expect fun t _ => ?_
  rw [sum_mul,expect_sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc,← expect_mul,mul_comm (𝔼 d, ‖hat (regressed A c T N B d t) j‖^2)]
  exact mul_le_mul_of_nonneg_left (frequency_gain h ha hc t j) (sq_nonneg _)

#print axioms integrated_gain

end Cyclic.Orders.Joint.Crossing
end
