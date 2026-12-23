import OrdersCrossingTranspose

/-! Both spectral factors at the same frequency
are evaluated on actual rows. The first is a mean squared
magnitude, the second is the squared magnitude of a mean. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable (g : ZMod p → ZMod p → ℂ)
open Cyclic.Orders.Flag.Shift (pair pair_hat)


def rowEnergy := 𝔼 t, ∑ j, ‖hat (g t) j‖^2 * ambiguity f (t,j)

def jointEnergy :=
  𝔼 t, ∑ j, shiftedMass g (t,j) * (ambiguity f (t,j) * ‖transMean g (t,j)‖^2)

lemma row_energy :
    (𝔼 z, spectral g z * ambiguity f z) = rowEnergy f g := by
  simp only [spectral,mul_assoc]
  exact plane_sum (fun z => ‖hat (g z.1) z.2‖^2 * ambiguity f z)

lemma joint_energy :
    (𝔼 z, differenceWeight (spectral g) z *
      (ambiguity f z * ‖transform (spectral g) z‖^2)) = jointEnergy f g := by
  simp only [difference_spectral,← spectral_transform,Complex.norm_conj,mul_assoc,jointEnergy]
  exact plane_sum (fun z => shiftedMass g z * (ambiguity f z * ‖transform (spectral g) z‖^2))

theorem joint_bound (hf : Bdd f) (hg : ∀ x, Bdd (g x)) :
    rowEnergy f g ^ 8 ≤ jointEnergy f g := by
  rw [← row_energy,← joint_energy]
  exact plane_eighth f hf (spectral_nonneg g) (spectral_total g hg)

#print axioms row_energy
#print axioms joint_energy
#print axioms joint_bound

end Cyclic.Orders.Joint.Crossing
end
