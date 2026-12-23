import OrdersRadixClearEvent

/-! The two values can be compared modulo an integer.
A margin at just the first point makes the lifted difference small.
No bound on the integer itself enters. -/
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
variable {ε : ℝ} {T : Point (ZMod p) → Prop}


lemma rowCut_add (a y : ℝ) (z : ℤ) : rowCut a (y+z) = rowCut a y := by
  rw [rowCut,rowCut,show y+(z:ℝ)-a = y-a+z by ring,Int.floor_add_intCast,Int.cast_add]
  ring

theorem rowCut_turn {a u v : ℝ} (hu : ClearAt a u ε)
    (h : ∃ z : ℤ, |u-v-z| < ε) : |rowCut a u - rowCut a v| < ε := by
  obtain ⟨z,hz⟩ := h
  have hv : |u-(v+z)| < ε := by rwa [← sub_sub]
  have he := rowCut_small hv hu.1 hu.2
  rw [rowCut_add] at he
  rwa [he]

def CloseTurns (f : Point (ZMod p) → Row H → ℝ) (ε : ℝ) (x y : Point (ZMod p)) :=
  ∀ j, ∃ z : ℤ, |f x j - f y j - z| < ε

theorem RowCongruence.turns (h : RowCongruence H axis S label f c)
    (a : ℝ) (ha : |a| ≤ 1) (hε : ε ≤ 1/4)
    (hx : S x) (hy : S y) (he : label x = label y) (hc : RowsClose H axis x y)
    (hclear : ∀ j, ClearAt a (f x j) ε) (hf : CloseTurns (H:=H) f ε x y) :
    (h.split (fun _ => a) (fun _ => ha)).digits x =
      (h.split (fun _ => a) (fun _ => ha)).digits y := by
  apply RowSplit.digits_equal _ hx hy he hc
  exact fun j => (rowCut_turn (hclear j) (hf j)).le.trans hε

#print axioms rowCut_add
#print axioms rowCut_turn
#print axioms RowCongruence.turns

end Cyclic.Orders.Joint.Radix
end
