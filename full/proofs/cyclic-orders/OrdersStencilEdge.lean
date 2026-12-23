import OrdersStencilWeight

/-! Only a unit split is used on each axis. The
coefficients of a same-tag difference are bounded integers, so
compatibility applies once to the combined signed words. -/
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


def height (B : AxisFamily n Y) (s : Slot p j) : Vec B.m := fun i => unaryValue B s i 1

lemma parts (h : Usable B s) (i : Fin B.m) : Realized n Y s (B.v i) (height B s i) := by
  simpa only [one_smul,height] using h.realized i (B.pos i)

lemma long (hn : 1 ≤ n) : 2^n + 2^(3*n) ≤ (2:ℕ)^(4*n) := by
  have hh : 2^n ≤ (2:ℕ)^(3*n) := Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3*n+1 ≤ 4*n by omega))
  rw [pow_succ,mul_two]
  omega

set_option maxHeartbeats 2000000 in
theorem difference (hn : 1 ≤ n) (hs : Usable B s) (hc : Compatible n e Y U s)
    {x y : ZMod p} (hxy : s.own x = s.own y) {z : Fin B.m → ℤ}
    (hz : ∀ i, (z i).natAbs ≤ 2^n)
    (he : B.D • (Y x - Y y) = ∑ i, z i • B.v i) :
    IBox e U (B.D • (s.F x - s.F y) - eval (height B s) z) := by
  choose a b ha hb h₁ h₂ hv hh using parts hs
  let w := B.D • Formal.edge x y - mix a z
  have hw : w.Valid s.own := ((Formal.valid_edge hxy).nsmul _).sub (mix_valid z ha)
  have hl : w.length ≤ 2^(4*n) := by
    apply (Formal.length_sub ..).trans
    rw [Formal.length_nsmul,Formal.length_edge,mul_one]
    exact (Nat.add_le_add B.bound (mix_length B.size h₁ hz)).trans (long hn)
  have hk : (mix b z).length ≤ 2^(4*n) :=
    (mix_length B.size h₂ hz).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : w.eval Y = (mix b z).eval Y := by
    unfold w
    rw [Formal.eval_sub,Formal.eval_nsmul,Formal.eval_edge,he,
      mix_eval,mix_eval,sub_eq_iff_eq_add']
    simp only [eval,← sum_add_distrib,← smul_add,hv]
  have ho := hc w (mix b z) hw (mix_valid z hb) hl hk ht
  unfold w at ho
  rw [Formal.eval_sub,Formal.eval_nsmul,Formal.eval_edge,mix_eval,mix_eval] at ho
  have hh' : eval (height B s) z = eval (fun i => (a i).eval s.F) z -
      eval (fun i => (b i).eval s.J) z := by
    simp only [eval,hh,smul_sub,sum_sub_distrib]
  rw [hh']
  convert ho using 1
  abel

#print axioms difference
end Cyclic.Orders.Joint.Stencil
end
