import OrdersCrossingAmbiguity

/-! The alternating Fourier coefficient and the
derivative mass are evaluated at the same difference. The
weight is arbitrary on the whole plane, with no condition
on individual fibres. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)


def transform (w : Plane p → ℝ) (z : Plane p) :=
  𝔼 v, (w v:ℂ) * pairing z v

def differenceWeight (w : Plane p → ℝ) (z : Plane p) :=
  𝔼 v, w (z+v) * w v

lemma kernel_difference (w : Plane p → ℝ) (i j : Plane p) :
    kernelEntry pairing w i j = transform w (i-j) := by
  simp only [kernelEntry,transform,mul_assoc,pairing_diff]

lemma difference_average (w F : Plane p → ℝ) :
    (𝔼 i, 𝔼 j, w i*w j*F (i-j)) = 𝔼 z, differenceWeight w z * F z := by
  simp only [differenceWeight,expect_mul]
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun j _ => ?_
  symm
  refine Fintype.expect_equiv (Equiv.addRight j) _ _ fun z => ?_
  change _ = w (z+j)*w j*F (z+j-j)
  rw [add_sub_cancel_right]

theorem plane_eighth (hf : Bdd f) {w : Plane p → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) ≤ 1) :
    (𝔼 i, w i * ambiguity f i)^8 ≤
      𝔼 z, differenceWeight w z * (ambiguity f z * ‖transform w z‖^2) := by
  have h := eighth pairing hw hm (waveRow f) (fun x => conj (f x))
    (fun x => by rw [Complex.norm_conj]; exact hf x) (auxiliary f) (auxiliary_bound f hf)
    (plane_tensor f)
  rw [← difference_average w (fun z => ambiguity f z * ‖transform w z‖^2)]
  simpa only [row_frequency,auxiliary_norm,kernel_difference,ambiguity,mul_assoc] using h

#print axioms kernel_difference
#print axioms difference_average
#print axioms plane_eighth

end Cyclic.Orders.Joint.Crossing
end
