import OrdersRadixRowAction

/-! A fixed unit interval gives the bounded representative
of the varying term. Round only the label correction. The remaining
integer records the full periods of both original quantities. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}
open NearFour.Exact.Pivot (signed signed_bound recombine)
variable {K L : ℕ} {x y : Point (ZMod p)}
variable {Λ : Type} {label : Point (ZMod p) → Λ}
open ArrayLift (Whole)
variable {f : Point (ZMod p) → Row H → ℝ} {c : Λ → Row H → ℝ}


def rowCut (a x : ℝ) := x - ⌊x-a⌋

def rowCarry (v x c a : ℝ) : ℤ := ⌊v - (x+c)⌋ + ⌊x-a⌋ + round c

lemma rowCut_bound {a : ℝ} (ha : |a| ≤ 1) (x : ℝ) : |rowCut a x| ≤ 2 := by
  rw [abs_le] at ha
  rw [rowCut,abs_le]
  constructor <;> linarith [Int.floor_le (x-a),Int.lt_floor_add_one (x-a)]

lemma rowCut_eq {v x c : ℝ} (hv : Whole (v-(x+c))) (a : ℝ) :
    v = rowCut a x + (c - round c) + (rowCarry v x c a : ℝ) := by
  obtain ⟨z,hz⟩ := hv
  rw [rowCarry,hz,Int.floor_intCast,Int.cast_add,Int.cast_add,rowCut]
  linarith

lemma rowCut_small {a x y ε : ℝ} (h : |x-y| < ε)
    (h₀ : ε ≤ rowCut a x - a) (h₁ : rowCut a x - a ≤ 1-ε) :
    rowCut a x - rowCut a y = x-y := by
  rw [rowCut] at h₀ h₁
  rw [abs_lt] at h
  have he : ⌊y-a⌋ = ⌊x-a⌋ :=
    Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [rowCut,rowCut,he]
  ring

#print axioms rowCut_bound
#print axioms rowCut_eq
#print axioms rowCut_small

end Cyclic.Orders.Joint.Radix
end
