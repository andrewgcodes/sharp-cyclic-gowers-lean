import OrdersMeetEvent

/-! Real coordinates of an integer tuple are zero-character
lifts. Evaluating a word on these lifts preserves equality in
both directions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Meet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]



def lift (z : ZMod p → Fin r → ℤ) : ZMod p → Vec r := fun x => realZ (z x)

theorem lifts {z : ZMod p → Fin r → ℤ} (hz : Digits.Tuple n z) : Lifts n (lift z) where
  size := hz.1
  bound x i := by
    change |(z x i:ℝ)| ≤ _
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast hz.2.1 x i
  character i := ⟨0,fun x => ⟨z x i,by simp [lift,realZ]⟩⟩
  regular := by
    intro
    refine Digits.after (show Three.Small n (defect z) from hz.2.2) _ ?_
    intro x y hh
    simpa only [lift,defect,map_sub,map_add] using congrArg (realZ (m:=r)) hh

lemma evaluate (z : ZMod p → Fin r → ℤ) (w : Formal (ZMod p)) :
    w.eval (lift z) = realZ (w.eval z) :=
  Formal.eval_map w realZ.toAddMonoidHom z

lemma equal {z : ZMod p → Fin r → ℤ} {v w : Formal (ZMod p)}
    (he : v.eval (lift z) = w.eval (lift z)) : v.eval z = w.eval z :=
  Digits.inj _ ((evaluate z v).symm.trans (he.trans (evaluate z w)))

#print axioms lifts
#print axioms equal
end Cyclic.Orders.Joint.Meet
end
