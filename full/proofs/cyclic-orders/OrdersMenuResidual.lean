import OrdersMenuRoute

/-! On a successful code, both the integral tensor test and the
short second tensor test hold for the same four points of the tag
fibre. The bound on the second tensor precedes the dilation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {p r n m l d : ℕ} {I J : Type}

lemma Integral.neg {x : I → ℝ} (hx : Integral x) : Integral (-x) := by
  simpa using hx.zsmul (-1)

lemma Bounded.neg {x : I → ℝ} (hx : Bounded n x) : Bounded n (-x) :=
  fun i => by simpa using hx i

lemma tensor_diff (x v : I → ℝ) (y : J → ℝ) (D : ℕ) :
    times x y + D • times v (-y) = times (x-D • v) y := by
  funext ij
  simp only [Pi.add_apply,Pi.smul_apply,times,Pi.neg_apply,Pi.sub_apply]
  simp only [nsmul_eq_mul]
  ring

variable [Fact (Nat.Prime p)]
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)

theorem residual [Fintype I] [DecidableEq I] [Fintype J] {M : ℕ} [NeZero M]
    {S : ZMod p → Prop} {s : Seed p M r} (hS : Covers S (2^n) s) (hr : r ≤ 2^m)
    {a : I → ZMod p} {x : I → ℝ} {z : ZMod p} (hx : Reads a x z)
    (v : ZMod p → I → ℝ)
    (hv : ∀ t, S t → Reads a (v t) t) (hb : ∀ t, S t → Bounded l (v t))
    {y : J → ℝ} (hy : Integral y) (hc : Bounded d y) :
    ∃ i j k t, S i ∧ S j ∧ S k ∧ S t ∧
      Integral (times (x - (v i-v j)) y + mult s.1 • times (v k-v t) (-y)) ∧
      IBox (max (l+1) (m+n)+1+d) (columns (seed a s.2) J) (times (v k-v t) (-y)) := by
  obtain ⟨c,i,j,k,t,hi,hj,hk,ht,he,hz⟩ := hS z
  have H := (hv k hk).sub (hv t ht)
  rw [← he] at H
  refine ⟨i,j,k,t,hi,hj,hk,ht,?_,outer_box
    (seed_box a s.2 c hr ((hb k hk).sub (hb t ht)) H) hy.neg hc.neg⟩
  rw [tensor_diff]
  have e := (hx.sub ((hv i hi).sub (hv j hj))).sub (H.scale (mult s.1))
  rw [hz,add_sub_cancel_left,sub_self] at e
  exact e.zero.times hy

#print axioms residual
end Cyclic.Orders.Joint.Menu
end
