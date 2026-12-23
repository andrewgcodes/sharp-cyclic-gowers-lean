import OrdersRadixDigitOrbit

/-! Use the same integer digits in every real linear
combination of the measured rows, and certify them for arbitrary
lists of physical offsets with the given bit bounds. -/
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
open ArrayLift (chainRate)
variable {ι : Type} {J D₀ A B₀ m : ℕ} {bits : ι → ℕ}


theorem Reliable.expansion (W : Reliable U C L K H axis T label f c)
    (hn : 2 ≤ n) (hh : ∀ i, Genuine (H i) D (axis i)) (ht : ∀ x, T x → D x)
    (hx : T x) (g : Row H → ℝ) :
    (∑ j, g j * rowVal H axis x j) =
      (∑ j, g j * rowCut W.cut (f x j)) +
      (∑ j, g j * (c (label x) j - round (c (label x) j))) +
      ∑ a : RowDigits H, (W.split.digits x a : ℝ) * (g a.1 * placeWeight H a) :=
  W.split.weighted hn hh hx (ht x hx) g

theorem Reliable.wide [NeZero p] [Fintype ι] (W : Reliable U C L K H axis T label f c)
    (hn : 1 ≤ n) (hi : Fintype.card ι ≤ J*n) (hb : ∑ i, bits i ≤ D₀*n^2)
    (b : Point (ZMod p)) (w : ι → Point (ZMod p)) :
    W.DigitOrbit (packedCost r U C (D₀+J)) (chainRate 3 (C+(D₀+J))+L) (offsets b w bits) :=
  W.from_orbit hn (W.readings.wide_test hn hi hb b w)

theorem Reliable.progression [NeZero p] (W : Reliable U C L K H axis T label f c)
    (hn : 1 ≤ n) (hm : m ≤ J*n) (D₀ : ℕ) (b g : Point (ZMod p)) (w : Fin m → Point (ZMod p)) :
    W.DigitOrbit (packedCost r U C (D₀+(J+1))) (chainRate 3 (C+(D₀+(J+1)))+L)
      (positions (D₀*n^2) b g w) :=
  W.from_orbit hn (W.readings.progression_test hn hm D₀ b g w)

#print axioms Reliable.expansion
#print axioms Reliable.wide
#print axioms Reliable.progression

end Cyclic.Orders.Joint.Radix
end
