import OrdersPolarCross
import OrdersGowersNearFourCanonical

/-! A translated and rescaled increment has a
joint defect set controlled by two copies of the original
defect set. The same pair of defects works for all axes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (Lifts Regular defect)
open NearFour.Exact.Test (turn_of_cast)
variable {d n : ℕ} {Z : ZMod p → Vec d}


def liftedStep (Z : ZMod p → Vec d) (b c x : ZMod p) :=
  (-6:ℝ) • (Z (b+c*x) - Z b)

lemma lifted_defect (Z : ZMod p → Vec d) (b c x y : ZMod p) :
    defect (liftedStep Z b c) (x,y) =
      (-6:ℝ) • (defect Z (b+c*x,b+c*y) - defect Z (b,b+c*(x+y))) := by
  have h : (b+c*x)+(b+c*y) = b+(b+c*(x+y)) := by ring
  simp only [defect,liftedStep,← smul_add,← smul_sub,h]
  congr 1
  abel

lemma lifted_regular [NeZero p] (hz : Regular n Z) (b c : ZMod p) :
    Regular (2*n) (liftedStep Z b c) := by
  let W := Cube.values (defect Z)
  let L := fun w : Vec d × Vec d => (-6:ℝ) • (w.1-w.2)
  refine (NearFour.Priority.value_card (defect (liftedStep Z b c)) (W ×ˢ W) L ?_).trans ?_
  · rintro ⟨x,y⟩
    exact ⟨(defect Z (b+c*x,b+c*y),defect Z (b,b+c*(x+y))),
      mem_product.mpr ⟨Cube.value_mem _ _,Cube.value_mem _ _⟩,(lifted_defect Z b c x y).symm⟩
  rw [card_product,two_mul,pow_add]
  exact Nat.mul_le_mul hz hz

lemma lifted_bound (hz : Lifts n Z) (b c x : ZMod p) (j : Fin d) :
    |liftedStep Z b c x j| ≤ (2:ℝ)^(n+4) := by
  rw [liftedStep,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 6),pow_add]
  have hl := (abs_sub _ _).trans (add_le_add (hz.bound (b+c*x) j) (hz.bound b j))
  linarith only [hl,abs_nonneg (Z (b+c*x) j - Z b j)]

#print axioms lifted_defect
#print axioms lifted_regular
#print axioms lifted_bound

end Cyclic.Orders.Joint.Polarize
end
