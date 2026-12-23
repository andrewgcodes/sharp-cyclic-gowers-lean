import OrdersClockAll

/-! A common gap after the comparison horizon is fixed.
This also leaves room to compare any two recurrent letters
on a common support of the stated density. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open NearFour.Slope (Gap)
variable {p k d e : ℕ}

def radius (e k d : ℕ) := (2:ℝ)^(e+d+k+5)

theorem radius_ge (e k d : ℕ) :
    3*((2:ℝ)^e+2^d*2^e) ≤ radius e k d ∧
      3*((2:ℝ)^(k+1)*(2^(e+1)+2^(e+1))) ≤ radius e k d := by
  have hd : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
  have hk : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hu : (2:ℝ)^e ≤ 2^e * 2^d := le_mul_of_one_le_right (by positivity) hd
  have hv : (2:ℝ)^e*2^d ≤ 2^e*2^d*2^k := le_mul_of_one_le_right (by positivity) hk
  have hw := mul_le_mul_of_nonneg_right hu (show 0 ≤ (2:ℝ)^k by positivity)
  simp only [radius,pow_add,pow_one]
  constructor <;> linarith only [hu,hv,hw,show 0 < (2:ℝ)^e by positivity]

namespace Return
variable [Fact (Nat.Prime p)] {H m n l w g x j : ℕ} {D : Point (ZMod p) → Prop}
  {F : Point (ZMod p) → ℝ} (Z : Return H m n l w g x j D F)

theorem clocks (h₁ : k+4 ≤ g) (hp : 2^(k+1) ≤ p)
    (hk : d+(k+2) ≤ g) (hd : x*(n+1)+1 ≤ 2^d) :
    ∃ W, Gap Z.chosen.U W (radius (g+(H+1)+1) k d) ∧
      Nonempty (Z.chosen.Clocks W k) := by
  refine Z.chosen.clocks (d:=d) Z.limit ?_ hp ?_ ?_ ?_
  · rwa [Z.relations]
  · rwa [Z.relations]
  · rwa [Z.copies,Z.ordinary]
  · rw [Z.relations]
    exact (radius_ge _ _ _).1


#print axioms clocks
end Return
end Cyclic.Orders.Joint.Response
end
