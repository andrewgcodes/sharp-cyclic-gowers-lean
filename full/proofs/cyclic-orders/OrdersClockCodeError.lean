import OrdersClockCodeJoint

/-! A joint defect of the radix tuple and of the lifted
character tuple determines the entire integer error defect. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)



open NearFour.Anchor (realZ)

lemma inj (n : ℕ) : Function.Injective (realZ (m:=n)) := by
  intro x y he
  funext i
  have hh : (x i:ℝ) = (y i:ℝ) := congrFun he i
  exact_mod_cast hh

omit [NeZero m] in
lemma error_defect {c : Vec l} {P : Fin r → Vec l}
    {Q : ZMod m → Vec l} {z : ZMod m → Fin r → ℤ} {w : ZMod m → Fin l → ℤ}
    (h : ∀ x, Q x = c + eval P (z x) + realZ (w x)) (a : ZMod m × ZMod m) :
    defect Q a = c + NearFour.Anchor.read P (defect z a) + realZ (defect w a) := by
  have ht (x) : Q x = c + NearFour.Anchor.read P (z x) + realZ (w x) := by
    rw [NearFour.Anchor.read_apply];exact h x
  simp only [defect,ht,map_add,map_sub]
  abel

lemma error_regular {c : Vec l} {P : Fin r → Vec l}
    {Q : ZMod m → Vec l} {z : ZMod m → Fin r → ℤ} {w : ZMod m → Fin l → ℤ}
    (h : ∀ x, Q x = c + eval P (z x) + realZ (w x))
    (hz : Regular n z) (hQ : Regular b Q) : Regular (n+b) w := by
  have hs := Small.combine (show Small n (defect z) from hz)
    (show Small b (defect Q) from hQ) Prod.mk
  refine after hs _ ?_
  intro x y hh
  obtain ⟨hx,hy⟩ := Prod.mk.inj hh
  rw [error_defect h x,error_defect h y,hx] at hy
  exact inj l (add_left_cancel hy)

#print axioms error_regular
end Cyclic.Orders.Joint.Digits
end
