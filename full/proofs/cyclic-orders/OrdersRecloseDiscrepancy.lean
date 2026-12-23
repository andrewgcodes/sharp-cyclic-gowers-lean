import OrdersReclosePrepared

/-! On every valid square, a bounded lift differing
from a real Freiman function by integral shifts has bounded
integral discrepancy. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open TripleSlope (companion entry)
open Refine (used)
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n m r q a v : ℕ}
    {S : Sheet p} {D E : Point (ZMod p) → Prop}
open Refine (shadow left right)
open Return.Anchored.Plan.Packet (point)
variable {i : Fin 3}
open NearFour.Slope (Quad alt4)
open Coord (integral)
variable {u : Point (ZMod p)} {P : Opposite p r}


lemma lift_discrepancy {T : ZMod p → Prop} {H F : ZMod p → Vec r} (hu : Quad T u)
    (hf : Freiman T F) (h : ∀ x, T x → ‖H x‖ ≤ 2^n ∧ integral (H x - F x)) :
    ‖alt4 H u‖ ≤ 2^(n+2) ∧ integral (alt4 H u) := by
  obtain ⟨ha,ia⟩ := h _ hu.1
  obtain ⟨hb,ib⟩ := h _ hu.2.1
  obtain ⟨hc,ic⟩ := h _ hu.2.2.1
  obtain ⟨hd,id'⟩ := h _ hu.2.2.2
  constructor
  · unfold alt4
    rw [pow_add]
    apply (norm_sub_le ..).trans
    have h₀ := (norm_add_le _ _).trans (add_le_add ha hb)
    have h₁ := (norm_sub_le _ _).trans (add_le_add h₀ hc)
    linarith only [h₁,hd]
  · rw [← sub_zero (alt4 H u),← Alternating.zero hf hu]
    convert (ia.sub ic).sub (id'.sub ib) using 1
    unfold alt4
    abel

lemma Opposite.Valid.bound (h : P.Valid n E i) {x y : ZMod p} (hxy : shadow E i x y) :
    ‖P.H (x,y)‖ ≤ 2^n ∧ Coord.integral (P.H (x,y) - P.base x y) := by
  refine ⟨?_,h.residue hxy⟩
  obtain ⟨z,hz⟩ := hxy
  have hb := (h.2.2 _ hz).1
  rwa [(TripleSlope.on_line i (x,y) z).1] at hb

lemma Opposite.Valid.right_discrepancy (h : P.Valid n E i) (ho : P.Ordinary E i)
    {x : ZMod p} (hu : Quad (shadow E i x) u) :
    ‖alt4 (fun y => P.H (x,y)) u‖ ≤ 2^(n+2) ∧ Coord.integral (alt4 (fun y => P.H (x,y)) u) :=
  lift_discrepancy hu (ho.base.1 x) (fun _ hy => h.bound hy)

lemma Opposite.Valid.left_discrepancy (h : P.Valid n E i) (ho : P.Ordinary E i)
    {y : ZMod p} (hu : Quad (fun x => shadow E i x y) u) :
    ‖alt4 (fun x => P.H (x,y)) u‖ ≤ 2^(n+2) ∧ Coord.integral (alt4 (fun x => P.H (x,y)) u) :=
  lift_discrepancy hu (ho.base.2 y) (fun _ hx => h.bound hx)

#print axioms lift_discrepancy
#print axioms Opposite.Valid.right_discrepancy
#print axioms Opposite.Valid.left_discrepancy

end Cyclic.Orders.Joint.Response
end
