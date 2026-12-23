import OrdersRadixRowExpr

/-! A single integer list expands every coordinate of a vector
of defining equations. The output and the defining equations
therefore use the very same signed digits. -/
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


abbrev VectorExpr (H : Fin r → Table p n) (Λ : Type) (d : ℕ) := Fin d → RowExpr H Λ

def vectorEval (q : VectorExpr H Λ d) (axis : Fin r → Fin 3)
    (label : Point (ZMod p) → Λ) (x : Point (ZMod p)) : Vec d :=
  fun j => (q j).eval axis label x

def vectorMain (q : VectorExpr H Λ d) (axis : Fin r → Fin 3)
    (f : Point (ZMod p) → Row H → ℝ) (a : ℝ) (x : Point (ZMod p)) : Vec d :=
  fun j => (q j).main axis f a x

def vectorCoefficient (q : VectorExpr H Λ d) (axis : Fin r → Fin 3)
    (x : Point (ZMod p)) (a : RowDigits H) : Vec d :=
  fun j => (q j).coefficient axis x a

def vectorRemainder (q : VectorExpr H Λ d) (axis : Fin r → Fin 3)
    (c : Λ → Row H → ℝ) (i : Fin 3) (t : Λ) (b : Low p) : Vec d :=
  fun j => (q j).remainder axis c i t b

theorem Reliable.expand_vector (W : Reliable U C L K H axis T label f c)
    (hn : 2 ≤ n) (hh : ∀ i, Genuine (H i) D (axis i)) (ht : ∀ x, T x → D x)
    (hx : T x) (q : VectorExpr H Λ d) :
    vectorEval q axis label x =
      rootSum (W.split.digits x) (vectorMain q axis f W.cut x)
        (vectorCoefficient q axis x) (fun i => vectorRemainder q axis c i (label x) (pairAt i x)) := by
  funext j
  simp only [vectorEval,rootSum,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    vectorMain,vectorCoefficient,vectorRemainder]
  exact W.expand_expr hn hh ht hx (q j)

theorem Reliable.root_congr (W : Reliable U C L K H axis T label f c)
    (hn : 2 ≤ n) (hh : ∀ i, Genuine (H i) D (axis i)) (ht : ∀ x, T x → D x)
    (hx : T x) (q : VectorExpr H Λ d) {Y : Vec d}
    (hy : Nil.integral (Y - vectorEval q axis label x)) :
    Nil.integral (Y - rootSum (W.split.digits x) (vectorMain q axis f W.cut x)
      (vectorCoefficient q axis x) (fun i => vectorRemainder q axis c i (label x) (pairAt i x))) := by
  rwa [← W.expand_vector hn hh ht hx q]

#print axioms Reliable.expand_vector
#print axioms Reliable.root_congr

end Cyclic.Orders.Joint.Radix
end
