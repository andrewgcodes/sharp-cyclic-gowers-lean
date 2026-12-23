import OrdersPolarSymmetric

/-! The factor from the translated copies cancels
the square of the diagonal denominator. The resulting
congruence is a symmetric bilinear cross term in the
rescaled positions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open Response (MeasuredGraph toSteps)
open Response.Refine (left right shadow)
open NearFour (Freiman)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (s : Fin 3) (a : Fin (G.H s).C.q)
    {h : X p 3} {w : Word 3} {i k : Fin 3}


def rescale {d : ℕ} (Z : ZMod p → Vec d) (j : Fin 3) (x : ZMod p) :=
  (-6:ℝ) • step G.u G.v (commonSlope 3) j Z x

def bilinearAt (x y : ZMod p) :=
  ((G.H s).C.Q a).bil
    (rescale G (G.H s).C.X (left s) x)
    (rescale G (G.H s).C.V (right s) y)

lemma scaled_cross (h : X p 3) (i k : Fin 3) :
    bilinearAt G s a (h i) (h k) + bilinearAt G s a (h k) (h i) = 36 * mixedAt G s a h i k := by
  simp only [bilinearAt,rescale,mixedAt,cross,xSteps,ySteps,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  ring

theorem angular_integral (hh : G.T h) (he : i ≠ k) :
    ∃ z : ℤ, angular G s a (h i) (h k) -
      (bilinearAt G s a (h i) (h k) + bilinearAt G s a (h k) (h i)) = z := by
  obtain ⟨z,hz⟩ := mixed_integer G s a hh (firstCopy 3)
    (show i ∉ (∅ : Word 3) by simp) (show k ∉ (∅ : Word 3) by simp) he
  refine ⟨36*z,?_⟩
  rw [angular_rect G s a h he,scaled_cross,← mul_sub,hz,Int.cast_mul,Int.cast_ofNat]

#print axioms scaled_cross
#print axioms angular_integral

end Cyclic.Orders.Joint.Polarize
end
