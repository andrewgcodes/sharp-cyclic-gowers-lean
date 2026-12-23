import OrdersFractionLift

/-! One of four arcs is enough per visible
fractional coordinate. A constant recentering leaves the
fractional value inside a closed interval of radius 1/8. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}


def arc (x : ℝ) : Fin 4 :=
  ⟨⌊4 * Int.fract x⌋₊,by
    apply (Nat.floor_lt (mul_nonneg (by norm_num) (Int.fract_nonneg x))).mpr
    push_cast
    linarith [Int.fract_lt_one x]⟩

def mid (i : Fin 4) : ℝ := ((i.val:ℝ) + 1/2)/4

lemma centered_arc {x : ℝ} {i : Fin 4} (h : arc x = i) :
    |Int.fract x - mid i| ≤ 1/8 := by
  subst i
  have h₁ := Nat.floor_le (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (Int.fract_nonneg x))
  have h₂ := Nat.lt_floor_add_one (4 * Int.fract x)
  unfold mid arc
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

lemma square_floor {x y z w : ℝ} {i : Fin 4} (he : x+y=z+w)
    (hx : arc x = i) (hy : arc y = i) (hz : arc z = i) (hw : arc w = i) :
    ⌊x⌋ + ⌊y⌋ = ⌊z⌋ + ⌊w⌋ := by
  have ha := abs_le.mp (centered_arc hx)
  have hb := abs_le.mp (centered_arc hy)
  have hc := abs_le.mp (centered_arc hz)
  have hd := abs_le.mp (centered_arc hw)
  have h₀ : |((⌊x⌋+⌊y⌋-(⌊z⌋+⌊w⌋):ℤ):ℝ)| < 1 := by
    unfold Int.fract at ha hb hc hd
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [ha,hb,hc,hd,he]
  have h₁ : |⌊x⌋+⌊y⌋-(⌊z⌋+⌊w⌋)| < (1:ℤ) := by exact_mod_cast h₀
  rw [abs_lt] at h₁
  omega

#print axioms centered_arc
#print axioms square_floor

end Cyclic.Orders.Joint.Fraction
end
