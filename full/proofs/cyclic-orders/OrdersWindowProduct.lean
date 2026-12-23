import OrdersWindowSmall

/-! Recover the line predicate on the product directly
from the three stored orientations of the original table. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



open NearFour.Sweep (site)
variable {p m : ℕ} [Fact (Nat.Prime p)] [NeZero m]

open Response (toSteps Point)
open Response.Return.Anchored.Plan.Packet (point)
open NearFour.Slope (alt4 Quad)
variable [AddCommGroup V]

omit [Fintype V] in
theorem product {A : Point (ZMod p) → Prop} {f : Point (ZMod p) → V} {R : V → Prop}
    (h : ∀ i a b q, Quad (A ∘ point i a b) q → R (alt4 (f ∘ point i a b) q)) :
    Lines (A ∘ (toSteps p).symm) (f ∘ (toSteps p).symm) R := by
  intro i x y z w hx hy hz hw hc he
  obtain ⟨a,b,hu⟩ := Corners.companion i x
  have h₀ := hu x (fun _ _ => rfl)
  have h₁ := hu y (fun j hj => (hc j hj).1)
  have h₂ := hu z (fun j hj => (hc j hj).1.trans (hc j hj).2.1)
  have h₃ := hu w (fun j hj => (hc j hj).1.trans ((hc j hj).2.1.trans (hc j hj).2.2))
  simp only [Function.comp_apply,h₀,h₁,h₂,h₃] at hx hy hz hw ⊢
  have ha : x i + y i - z i = w i := by rw [he,add_sub_cancel_left]
  have hq : Quad (A ∘ point i a b) (x i,y i,z i) :=
    ⟨hx,hy,hz,by simpa only [Function.comp_apply,ha] using hw⟩
  have H := h i a b _ hq
  simpa only [alt4,Function.comp_apply,ha,sub_add_eq_sub_sub] using H

#print axioms product
end Cyclic.Orders.Joint.Window
end
