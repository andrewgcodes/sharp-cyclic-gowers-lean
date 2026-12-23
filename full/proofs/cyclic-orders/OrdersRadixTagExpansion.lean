import OrdersRadixTagProjection

/-! The same signed digits work for every choice of singleton
multipliers. The coefficient of a digit depends on that singleton
alone. All label corrections remain functions of just a tag and
two physical inputs. -/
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


def digitMultiplier (H : Fin r → Table p n) (g : Row H → ZMod p → ℝ)
    (a : RowDigits H) (u : ZMod p) := g a.1 u * placeWeight H a

def coreContribution (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (g : Row H → ZMod p → ℝ) (q : Point (ZMod p) → Row H → ℝ)
    (a : ℝ) (x : Point (ZMod p)) :=
  ∑ j, rowMultiplier H axis g x j * rowCut a (q x j)

theorem Reliable.tagged (W : Reliable U C L K H axis T label f c)
    (hn : 2 ≤ n) (hh : ∀ i, Genuine (H i) D (axis i)) (ht : ∀ x, T x → D x)
    (hx : T x) (g : Row H → ZMod p → ℝ) :
    (∑ j, rowMultiplier H axis g x j * rowVal H axis x j) =
      coreContribution H axis g f W.cut x +
      (∑ a : RowDigits H, (W.split.digits x a : ℝ) *
        digitMultiplier H g a (tripleVec x (axis a.1.1))) +
      ∑ i, taggedTerm H axis g c i (label x) (pairAt i x) := by
  rw [W.expansion hn hh ht hx (rowMultiplier H axis g x),tagged_sum,add_right_comm]
  rfl

#print axioms Reliable.tagged

end Cyclic.Orders.Joint.Radix
end
