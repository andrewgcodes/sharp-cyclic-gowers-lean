import OrdersCrossingDirections

/-! The weighted plane estimate applies to the
original full derivative pairing at every arity. No
preliminary restriction on the two live directions is made. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
open Cyclic.Orders.Flag (X der avg corner der_bound)
variable {r : ℕ}


def twoRows (V : X p (r+2) → ℂ) (h : X p r) (x y : ZMod p) :=
  V (Fin.cons x (Fin.cons y h))

lemma two_row_mean (V : X p (r+2) → ℂ) :
    (𝔼 v, avg f v * conj (V v)) =
      𝔼 h, correlation (der f h) (twoRows V h) := by
  rw [expect_cons]
  conv_lhs =>
    arg 2
    ext x
    rw [expect_cons]
  simp only [two_directions,correlation,twoRows]
  exact (NearFour.Exact.Weyl.exchange
    (fun (h : X p r) (x y : ZMod p) =>
      autocorr (clockDiff (der f h) x) y * conj (V (Fin.cons x (Fin.cons y h))))).symm

theorem original_joint (hf : Bdd f) (V : X p (r+2) → ℂ) (hv : Bdd V)
    {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ (𝔼 v, avg f v * conj (V v)).re) :
    η^16 ≤ 𝔼 h, jointEnergy (der f h) (twoRows V h) := by
  rw [two_row_mean] at hc
  exact averaged_joint (fun h => der f h) (twoRows V)
    (fun h => der_bound hf h) (fun _ _ _ => hv _) hη hc

#print axioms two_row_mean
#print axioms original_joint

end Cyclic.Orders.Joint.Crossing
end
