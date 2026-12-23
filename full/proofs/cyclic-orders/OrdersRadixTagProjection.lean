import OrdersRadixCarryBudget

/-! For a row of a measured pair, the multiplier sees the
complementary singleton. Fixing the tag therefore lets the correction
omit the first input of the pair, even after multiplication. -/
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
open Rebase (Low)


def skipRole (i : Fin 3) := pairSlot i 0

def outsideValue (i : Fin 3) (b : Low p) : ZMod p := ![b 0,b 0,b 1] i

lemma skip_ne (i : Fin 3) : skipRole i ≠ i := by
  fin_cases i <;> decide

lemma outside_value (i : Fin 3) (x : Point (ZMod p)) :
    outsideValue i (pairAt (skipRole i) x) = tripleVec x i := by
  fin_cases i <;> rfl

def rowMultiplier (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (g : Row H → ZMod p → ℝ) (x : Point (ZMod p)) (j : Row H) :=
  g j (tripleVec x (axis j.1))

def taggedTerm (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (g : Row H → ZMod p → ℝ) (c : Λ → Row H → ℝ) (i : Fin 3) (a : Λ) (b : Low p) :=
  ∑ j : Row H, if i = skipRole (axis j.1) then
    g j (outsideValue (axis j.1) b) * (c a j - round (c a j)) else 0

theorem tagged_sum (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (g : Row H → ZMod p → ℝ) (c : Λ → Row H → ℝ) (a : Λ) (x : Point (ZMod p)) :
    (∑ i, taggedTerm H axis g c i a (pairAt i x)) =
      ∑ j, rowMultiplier H axis g x j * (c a j - round (c a j)) := by
  unfold taggedTerm
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq',if_pos (mem_univ _),outside_value]
  rfl

#print axioms skip_ne
#print axioms outside_value
#print axioms tagged_sum

end Cyclic.Orders.Joint.Radix
end
