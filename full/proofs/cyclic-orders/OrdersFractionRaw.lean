import OrdersFractionNormalize
import OrdersApexExactFourFinish

/-! Read the actual selected integer rows before
any digit splitting. The remaining coordinates are shared
by every linear readout. -/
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
open Tall (labelExp wordExp entropyExp)
variable [Tall.Scale]
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}


structure Raw (A t : ℕ) (D : ZMod p × ZMod p → Prop)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (f : ZMod p → ZMod p → Vec d) where
  m : ℕ
  l : ℕ
  a : Fin m → Fin d
  q : ℕ
  v : Fin l → Fin d → ℤ
  P : Fin l → BiAffine r s
  z : ZMod p → ZMod p → Fin l → ℤ
  injective : Function.Injective a
  left : m ≤ 4*A*t^labelExp
  width : l ≤ d
  pos : 1 ≤ q
  side : ∀ x y, D (x,y) → ∀ i, (z x y i).natAbs ≤ 2^(A*t^wordExp)
  equation : ∀ x y, D (x,y) → ∀ i,
    (q:ℝ) * (∑ j, (v i j:ℝ)*f x y j) = (P i).eval (Z x) (Y y) + z x y i
  span : ∀ u : Vec d, ∃ (b : Vec m) (c : Vec l),
    ∑ i, c i • row (v i) = u - ∑ j, b j • axis (a j)

theorem raw (ht : 2 ≤ t) (hd : d ≤ A*t^wordExp) (h : Tall.Resolved A t D Z Y f) :
    Nonempty (Raw A t D Z Y f) := by
  obtain ⟨q,T,hq,_,hsize,hb,hread⟩ := h
  obtain ⟨m,a,hi,hm,hs⟩ := Pivot.complete T
  obtain ⟨l,hl,v,hv,hrows⟩ := Pivot.rows T
  choose P hP using fun i => hread (v i) (hv i)
  choose! z hz htest using fun x y hx i => hP i x y hx
  refine ⟨⟨m,l,a,q,v,P,z,Pivot.inj_coord hi,Tall.pivot_count hi hm ht hd hsize hb,hl,hq,hz,htest,?_⟩⟩
  intro u
  obtain ⟨b,hb'⟩ := hs u
  exact ⟨b,hrows _ hb'⟩

#print axioms raw

end Cyclic.Orders.Joint.Fraction
end
