import OrdersRadixTagExpansion

/-! The multiplier of each measured row sees the complementary
singleton. Any omitted term sees two inputs and the tag. These
dependencies persist in the exact real expansion. -/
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
variable {d : ℕ}


structure RowExpr (H : Fin r → Table p n) (Λ : Type) where
  base : Point (ZMod p) → ℝ
  factor : Row H → ZMod p → ℝ
  omitted : Fin 3 → Λ → Low p → ℝ

def RowExpr.eval (q : RowExpr H Λ) (axis : Fin r → Fin 3) (label : Point (ZMod p) → Λ)
    (x : Point (ZMod p)) :=
  q.base x + (∑ j, rowMultiplier H axis q.factor x j * rowVal H axis x j) +
    ∑ i, q.omitted i (label x) (pairAt i x)

def RowExpr.main (q : RowExpr H Λ) (axis : Fin r → Fin 3)
    (f : Point (ZMod p) → Row H → ℝ) (a : ℝ) (x : Point (ZMod p)) :=
  q.base x + coreContribution H axis q.factor f a x

def RowExpr.coefficient (q : RowExpr H Λ) (axis : Fin r → Fin 3)
    (x : Point (ZMod p)) (a : RowDigits H) :=
  digitMultiplier H q.factor a (tripleVec x (axis a.1.1))

def RowExpr.remainder (q : RowExpr H Λ) (axis : Fin r → Fin 3)
    (c : Λ → Row H → ℝ) (i : Fin 3) (t : Λ) (b : Low p) :=
  q.omitted i t b + taggedTerm H axis q.factor c i t b

theorem Reliable.expand_expr (W : Reliable U C L K H axis T label f c)
    (hn : 2 ≤ n) (hh : ∀ i, Genuine (H i) D (axis i)) (ht : ∀ x, T x → D x)
    (hx : T x) (q : RowExpr H Λ) :
    q.eval axis label x =
      q.main axis f W.cut x +
      (∑ a, (W.split.digits x a : ℝ) * q.coefficient axis x a) +
      ∑ i, q.remainder axis c i (label x) (pairAt i x) := by
  unfold RowExpr.eval RowExpr.main RowExpr.coefficient RowExpr.remainder
  rw [W.tagged hn hh ht hx q.factor,sum_add_distrib]
  abel

#print axioms Reliable.expand_expr

end Cyclic.Orders.Joint.Radix
end
