import OrdersMarkFrame

/-! Stable differences hold for the first free position
on every selected plane, including across two different lines. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}


open Return.Anchored.Plan.Packet (point location Panel locate)
open TripleSlope (companion)
variable {i j l : Fin 3}

namespace Frame
variable (A : Frame p i j l)

omit [NeZero p] in
theorem present {z x y : ZMod p} (h : D (A.path z x y)) : used D i x :=
  ⟨_,h,(locate i _).symm.trans ((A.panel z).first x y)⟩

omit [NeZero p] in
theorem stable (h : Good X n D i) :
    ∀ z s t, A.slice D z (s,t) → ∀ s' t', A.slice D z (s',t') →
      ∀ w, Realizes X (t-t') w → ‖w‖ ≤ eps n → X t - X t' = w :=
  fun _ _ _ h₀ _ _ h₁ => h.2 _ (A.present h₀) _ (A.present h₁)

variable {P : ZMod p → ZMod p × ZMod p → Prop}

def pull (P : ZMod p → ZMod p × ZMod p → Prop) (x : Point (ZMod p)) :=
  P (A.order.symm x).1 (A.order.symm x).2

theorem recover (hs : ∀ z y, P z y → A.slice D z y)
    (hp : eps v ≤ pr (fun z : Point (ZMod p) => P z.1 z.2)) :
    (∀ x, A.pull P x → D x) ∧ eps v ≤ pr (A.pull P) ∧ A.slice (A.pull P) = P := by
  have he : A.slice (A.pull P) = P := by
    funext z y
    change P (A.order.symm (A.order (z,y))).1 (A.order.symm (A.order (z,y))).2 = P z y
    rw [Equiv.symm_apply_apply]
  refine ⟨?_,?_,he⟩
  · intro x hx
    have hw := hs (A.order.symm x).1 (A.order.symm x).2 hx
    change D (A.order (A.order.symm x)) at hw
    rwa [Equiv.apply_symm_apply] at hw
  rw [← A.measure (A.pull P),he]
  exact hp

#print axioms recover
end Frame
end Refine
end Cyclic.Orders.Joint.Response
end
