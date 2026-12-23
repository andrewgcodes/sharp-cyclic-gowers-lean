import OrdersMeetPair
import OrdersReturnNearFourTest

/-! Bound signed combinations before applying any
letters. The word lengths use only the axis count and the
original coefficient sizes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stencil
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

open Cyclic.Orders.NearFour.PairProof (Slot Compatible Usable Realized unaryValue Surface values)
open Formal (Valid)
open Menu (eval cost)
variable {Y : ZMod p → Vec r} {B : AxisFamily n Y} {s : Slot p j} {U : Vec d}
  {F : ZMod p → ZMod p → ℝ}


def mix (w : Fin m → Formal (ZMod p)) (z : Fin m → ℤ) : Formal (ZMod p) :=
  ∑ i, z i • w i

lemma mix_length {w : Fin m → Formal (ZMod p)} {z : Fin m → ℤ}
    (hm : m ≤ n) (hw : ∀ i, (w i).length ≤ 2^n) (hz : ∀ i, (z i).natAbs ≤ 2^n) :
    (mix w z).length ≤ 2^(3*n) := by
  apply (Formal.length_sum ..).trans
  have h (i : Fin m) (_ : i ∈ univ) : (z i • w i).length ≤ 2^n*2^n := by
    rw [Formal.length_zsmul]
    exact Nat.mul_le_mul (hz i) (hw i)
  apply (sum_le_sum h).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,show 3*n=n+(n+n) by omega,pow_add,pow_add]
  exact Nat.mul_le_mul_right _ (hm.trans Nat.lt_two_pow_self.le)

omit [NeZero p] in
lemma mix_valid {X : Type} {t : ZMod p → X} {w : Fin m → Formal (ZMod p)}
    (z : Fin m → ℤ) (hw : ∀ i, (w i).Valid t) :
    (mix w z).Valid t := Formal.Valid.sum (fun i _ => (hw i).zsmul _)

lemma mix_eval {V : Type} [AddCommGroup V] (w : Fin m → Formal (ZMod p))
    (z : Fin m → ℤ) (g : ZMod p → V) :
    (mix w z).eval g = eval (fun i => (w i).eval g) z := by
  simp only [mix,Formal.eval_sum,Formal.eval_zsmul,eval]

#print axioms mix_length
#print axioms mix_eval
end Cyclic.Orders.Joint.Stencil
end
