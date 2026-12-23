import OrdersPolarMarked

/-! Identify the marked score with the masked
fourth-moment average. The two independent variables in
that moment remain under the common expectation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}


variable [NeZero p]

def maskedMean (γ : Fin m → ZMod p) (w : ZMod p → ℝ) (f : ZMod p → ℂ)
    (E : X p r → Prop) (V : X p r → Vec m →ₗ[ℝ] ℝ) :=
  𝔼 t, w t * 𝔼 a, 𝔼 b, (𝔼 h, avg (fourthFn f a b t) h *
    masked E (fun x => e (-(V x (centered γ t)))) h).re

theorem masked_score (γ : Fin m → ZMod p) (w : ZMod p → ℝ) (f : ZMod p → ℂ)
    (E : X p r → Prop) (V : X p r → Vec m →ₗ[ℝ] ℝ) :
    maskedMean γ w f E V = Weights.score γ w (marked E f) V := by
  unfold maskedMean Weights.score
  simp_rw [← marked_weight γ w f E _ V]
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro t _
  rw [← mul_expect]
  congr 1
  simp only [expect_mul,Complex.re_expect]
  conv_rhs =>
    rw [expect_comm]
    arg 2
    ext a
    rw [expect_comm]

#print axioms masked_score

end Cyclic.Orders.Joint.Polarize
end
