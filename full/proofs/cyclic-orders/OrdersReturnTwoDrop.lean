import OrdersStencilRows

/-! Divide the real generators by both positive
multipliers at once, leaving the integer coefficients unaltered. -/
noncomputable section
namespace Cyclic.Orders.Joint.ReturnTwo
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

open Stencil (GoodRows)
open Ordered (D Row)
open Denom.Exact (ev)
open Stack (Family uncurryRow)
variable {a s N : ℕ} {W : Vec d} {V : Vec m} {f : ZMod p → ZMod p → ℝ}
    {S : ZMod p → Prop} {o : ZMod p}


def plain (q : ℕ) (f : ZMod p → ZMod p → ℝ) (a x : ZMod p) := q • f a x

lemma unscale {q D₀ : ℕ} (hq : 1 ≤ q) (hD : 1 ≤ D₀)
    (h : GoodRows k b a (plain q f) D₀ S o V) :
    ∃ V' : Vec m, GoodRows k b a f 1 S o V' := by
  refine ⟨fun i => ((D₀*q:ℕ):ℝ)⁻¹ * V i,h.1,?_⟩
  intro x hx
  obtain ⟨u,hu⟩ := h.2 x hx
  refine ⟨u,?_⟩
  intro y z he
  obtain ⟨c,hc,ht⟩ := hu y z he
  rw [one_smul]
  refine ⟨c,hc,Packing.divide_real (Nat.mul_pos hD hq) ?_⟩
  rw [mul_smul]
  simpa only [plain,smul_sub] using ht

#print axioms unscale
end Cyclic.Orders.Joint.ReturnTwo
end
