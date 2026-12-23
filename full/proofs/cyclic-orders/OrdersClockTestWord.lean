import OrdersClockFitAll

/-! Only the original input progression is used to
absorb the measured signed words, for all lengths at once. -/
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

variable {N : ℕ}
open NearFour.Three (box_add box_sub)

open NearFour (Formal)
open NearFour.Three (Enforce)
open NearFour.Formal (eval_apply eval_map)
variable {X : Type} {q j : ℕ} {w : Formal (ZMod m)}



lemma act {u : ZMod m → ℝ} (h : ∀ x, IBox n W (u x)) (hw : w.length ≤ 2^j) :
    IBox (j+1+n) W (w.eval u) := by
  rw [← Stack.net_eval]
  exact Wide.grouped h ((Stack.net_mass w).trans ((Nat.mul_le_mul_right _ hw).trans_eq
    (pow_succ _ _).symm))

lemma kill {P : Vec r} {z : ZMod m → Fin r → ℤ} (hz : w.eval z = 0) :
    w.eval (fun x => eval P (z x)) = 0 := by
  let L := (NearFour.Anchor.read P).toAddMonoidHom
  have h : (fun x => eval P (z x)) = fun x => L (z x) :=
    funext fun _ => (NearFour.Anchor.read_apply _ _).symm
  rw [h,Formal.eval_map,hz,map_zero]

theorem test_one {T : ZMod m → ℝ} {P : Vec r} {z : ZMod m → Fin r → ℤ}
    (hf : ∀ x, IBox n W (q • f x - (T x + eval P (z x))))
    (hv : w.Valid T) (hw : w.length ≤ 2^j) (hz : w.eval z = 0) :
    IBox (j+1+n) W (q • w.eval f) := by
  let L : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => q • x) (fun x y => smul_add q x y)
  let u := fun x => eval P (z x)
  have h := act (u:=(fun x => L (f x)) - (T+u)) hf hw
  have he : w.eval u = 0 := kill hz
  rw [Formal.eval_sub_fun,Formal.eval_add_fun,Formal.eval_map,hv.eval_eq_zero _ (fun _ _ h => h),
    he,add_zero,sub_zero] at h
  exact h

#print axioms test_one
end Cyclic.Orders.Joint.Digits
end
