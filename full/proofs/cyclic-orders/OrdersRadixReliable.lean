import OrdersRadixClearRows

/-! The empirical label stays fixed when the successful set
is restricted. The separate correction label may have any type.
The comparison concerns the integer digits. -/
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


structure Reliable (U C L K : ℕ) (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (T : Point (ZMod p) → Prop) (label : Point (ZMod p) → Λ)
    (f : Point (ZMod p) → Row H → ℝ) (c : Λ → Row H → ℝ) where
  readings : FamilyRows U C L K H axis T
  congruence : RowCongruence H axis T label f c
  cut : ℝ
  bound : |cut| ≤ 1
  margin : ∀ x, T x → ∀ j, ClearAt cut (f x j) (eps ((U+11)*n))

def Reliable.split (W : Reliable U C L K H axis T label f c) :=
  W.congruence.split (fun _ => W.cut) (fun _ => W.bound)

theorem Reliable.agree (W : Reliable U C L K H axis T label f c)
    (hn : 1 ≤ n) (hx : T x) (hy : T y)
    (he : label x = label y) (hc : RowsClose H axis x y)
    (hf : CloseTurns (H:=H) f (eps ((U+11)*n)) x y) :
    W.split.digits x = W.split.digits y :=
  W.congruence.turns W.cut W.bound (margin_small U hn) hx hy he hc (W.margin x hx) hf

theorem Reliable.near (W : Reliable U C L K H axis T label f c)
    (hn : 1 ≤ n) (hx : T x) (hy : T y)
    (he : label x = label y) (hq : W.readings.label x = W.readings.label y)
    (hd : W.readings.family.Near (eps (L*n)) x y)
    (hf : CloseTurns (H:=H) f (eps ((U+11)*n)) x y) :
    W.split.digits x = W.split.digits y :=
  W.agree hn hx hy he (W.readings.compare _ _ hx hy hq hd) hf

#print axioms Reliable.agree
#print axioms Reliable.near

end Cyclic.Orders.Joint.Radix
end
