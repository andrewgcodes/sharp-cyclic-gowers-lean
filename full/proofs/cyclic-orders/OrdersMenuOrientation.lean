import OrdersMenuResidual
import OrdersMenuLine

/-! A menu is fixed for one of the two orientations before the
code and the displacement vectors are chosen. The same code is
allowed to be tested against any number of charts at once. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Cyclic.Orders.Joint.Dilation (Seed mult)

variable {p r s d n m k l t j : ℕ} {I J X : Type}

def pull (e : X → I) (v : I → ℝ) : X → ℝ := v ∘ e

lemma box_pull (e : X → I) {v : I → ℝ} {U : Fin d → I → ℝ}
    (h : IBox k U v) : IBox k (pull e ∘ U) (pull e v) := by
  obtain ⟨z,hz,rfl⟩ := h
  refine ⟨z,hz,?_⟩
  funext i
  simp only [ev,pull,Function.comp_apply,Finset.sum_apply,Pi.smul_apply]

variable [Fact (Nat.Prime p)] [Fintype I] [DecidableEq I] [Fintype J]

theorem routed (e : X → I × J) (s : Seed p m r) (c : Dilation.Strings (2^t) r)
    {a : I → ZMod p} {x v : I → ℝ} {y : J → ℝ}
    (hr : r ≤ 2^k) (hx : Reads a x (mult s.1 * Dilation.code s.2 c))
    (hv : Reads a v (Dilation.code s.2 c)) (hb : Bounded l v)
    (hy : Integral y) (hc : Bounded j y) :
    Integral (pull e (times x y) + mult s.1 • pull e (times v (-y))) ∧
    IBox (max l (k+t)+1+j) (pull e ∘ columns (seed a s.2) J) (pull e (times v (-y))) := by
  have H := hx.sub (hv.scale (mult s.1))
  rw [sub_self] at H
  refine ⟨fun i => ?_,box_pull e (outer_box (seed_box a s.2 c hr hb hv) hy.neg hc.neg)⟩
  have h := H.zero.times hy
  rw [← tensor_diff] at h
  exact h (e i)

def price (I J : Type) [Fintype I] [Fintype J] (r : ℕ) :=
  (Fintype.card I + r) * Fintype.card J

omit [Fact (Nat.Prime p)] [DecidableEq I] in
lemma price_eq : Fintype.card ((I ⊕ Fin r) × J) = price I J r := by
  simp [price]

#print axioms routed
end Cyclic.Orders.Joint.Menu
end
