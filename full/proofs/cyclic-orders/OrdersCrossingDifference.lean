import OrdersCrossingDensity

/-! Parseval in a shared translation expresses
the difference weight by the squared mass of a shifted
product. Only the conjugated row needs to be translated. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable (g : ZMod p → ZMod p → ℂ)
open Cyclic.Orders.Flag.Shift (pair pair_hat)


def shiftedMass (z : Plane p) :=
  𝔼 s, 𝔼 v, ‖hat (Flag.Shift.pair (g (z.1+s)) (g s) v) z.2‖^2

lemma shift_parseval (f g : ZMod p → ℂ) (j : ZMod p) :
    (𝔼 v, ‖hat (Flag.Shift.pair f g v) j‖^2) =
      ∑ l, ‖hat f (l+j)‖^2 * ‖hat g l‖^2 := by
  have h := parseval (fun v => conj (hat (Flag.Shift.pair f g v) j))
  simp only [pair_hat,Complex.norm_conj,norm_mul,mul_pow] at h
  exact h.symm

lemma difference_slice (z : Plane p) (s : ZMod p) :
    (𝔼 l, spectral g (z+(s,l)) * spectral g (s,l)) =
      (p:ℝ) * 𝔼 v, ‖hat (Flag.Shift.pair (g (z.1+s)) (g s) v) z.2‖^2 := by
  rw [shift_parseval,Fintype.expect_eq_sum_div_card,ZMod.card,
    div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne p)),mul_sum,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [spectral,Prod.fst_add,Prod.snd_add,add_comm z.2 l]
  ring

theorem difference_spectral (z : Plane p) :
    differenceWeight (spectral g) z = (p:ℝ) * shiftedMass g z := by
  rw [differenceWeight,← univ_product_univ,expect_product,shiftedMass,mul_expect]
  exact expect_congr rfl fun s _ => difference_slice g z s

#print axioms shift_parseval
#print axioms difference_slice
#print axioms difference_spectral

end Cyclic.Orders.Joint.Crossing
end
