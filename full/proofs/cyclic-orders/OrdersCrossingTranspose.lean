import OrdersCrossingDifference

/-! The second spectral coefficient is the
conjugate of the mean Fourier coefficient of the transposed
row product. This fixes both signs in the alternating pairing. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable (g : ZMod p → ZMod p → ℂ)
open Cyclic.Orders.Flag.Shift (pair pair_hat)


def transposed (t u y : ZMod p) := g y (u+t) * conj (g y u)

def transMean (z : Plane p) := 𝔼 u, hat (transposed g z.1 u) z.2

lemma transposed_mean (z : Plane p) :
    transMean g z = 𝔼 y, autocorr (g y) z.1 * conj (chi z.2 y) := by
  simp only [transMean,hat,transposed]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [autocorr,expect_mul]
  exact expect_congr rfl fun u _ => by rw [mul_comm (g y (u+z.1))]

lemma pairing_transpose (z : Plane p) (y l : ZMod p) :
    conj (pairing z (y,l)) = chi l z.1 * conj (chi z.2 y) := by
  simp only [pairing,map_mul,starRingEnd_self_apply]
  rw [mul_comm,show chi z.1 l = chi l z.1 by rw [chi,chi,mul_comm]]

theorem spectral_transform (z : Plane p) :
    conj (transform (spectral g) z) = transMean g z := by
  rw [transform,conj_expect,transposed_mean]
  simp only [map_mul,Complex.conj_ofReal,spectral,Complex.ofReal_mul,
    Complex.ofReal_natCast,map_natCast,mul_assoc]
  refine (complex_plane_sum (fun v => ((‖hat (g v.1) v.2‖^2:ℝ):ℂ) * conj (pairing z v))).trans ?_
  refine expect_congr rfl fun y _ => ?_
  rw [autocorr_expansion,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [pairing_transpose,mul_assoc]

#print axioms transposed_mean
#print axioms pairing_transpose
#print axioms spectral_transform

end Cyclic.Orders.Joint.Crossing
end
