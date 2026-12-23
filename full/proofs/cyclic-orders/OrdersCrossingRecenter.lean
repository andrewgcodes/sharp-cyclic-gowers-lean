import OrdersCrossingIntegrated

/-! A final uniform shift turns the squared Fourier
mass into the signed derivative pairing. The prefactor
is a single disk independent of the new pivot. -/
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
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {η : ℝ}


def recenter (g : ZMod p → ZMod p → ℂ) (q t y : ZMod p) :=
  g t (q+y) * conj (g t q)

lemma recenter_mean (g : ZMod p → ZMod p → ℂ) (t y : ZMod p) :
    (𝔼 q, recenter g q t y) = autocorr (g t) y :=
  expect_congr rfl fun _ _ => mul_comm _ _

lemma autocorr_pair (u v : ZMod p → ℂ) :
    (𝔼 y, autocorr u y * conj (autocorr v y)).re =
      ∑ j, ‖hat v j‖^2 * ‖hat u j‖^2 := by
  rw [row_expansion,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hat_autocorr,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]

theorem recenter_score (g : ZMod p → ZMod p → ℂ) :
    (𝔼 q, (correlation f (recenter g q)).re) = rowEnergy f g := by
  rw [← Complex.re_expect]
  unfold correlation
  rw [NearFour.Exact.Weyl.exchange (fun q t y =>
    autocorr (clockDiff f t) y * conj (recenter g q t y)),Complex.re_expect]
  refine expect_congr rfl fun t _ => ?_
  simp only [← mul_expect,← conj_expect,recenter_mean]
  exact autocorr_pair (clockDiff f t) (g t)

#print axioms recenter_mean
#print axioms autocorr_pair
#print axioms recenter_score

end Cyclic.Orders.Joint.Crossing
end
