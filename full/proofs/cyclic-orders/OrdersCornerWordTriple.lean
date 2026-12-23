import OrdersCornerWordDiagonal

/-! Check that a four-term relation differing in one
product coordinate is exactly an internal line relation
in the stored order of the three coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Corners
open Finset
open Coefficients.Grid (grid Product)
open Cube (pr)
open Menu (eval cost)
open NearFour.Metric (Close)
open Denom.Exact (ev IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k d m n : ℕ} {I H V E : Type}
  [AddCommGroup H] [AddCommGroup V] [NormedAddCommGroup E]


open Response (toSteps Point)
open Response.Return.Anchored.Plan.Packet (point)
open NearFour.Slope (alt4 Quad)
variable {p : ℕ} [NeZero p]
abbrev Triple (p : ℕ) := Fin 3 → ZMod p

omit [NeZero p] in
lemma companion (i : Fin 3) (x : Triple p) :
    ∃ a b, ∀ y : Triple p, (∀ j, j ≠ i → x j = y j) →
      (toSteps p).symm y = point i a b (y i) := by
  fin_cases i
  · refine ⟨x 1,x 2,fun y h => ?_⟩
    rw [h 1 (by decide),h 2 (by decide)]
    rfl
  · refine ⟨x 0,x 2,fun y h => ?_⟩
    rw [h 0 (by decide),h 2 (by decide)]
    rfl
  refine ⟨x 0,x 1,fun y h => ?_⟩
  rw [h 0 (by decide),h 1 (by decide)]
  rfl

omit [NeZero p] in
theorem line {π : E →+ V} {P : Fin d → V} {A : Point (ZMod p) → Prop}
    {f : Point (ZMod p) → V}
    (h : ∀ i a b q, Quad (A ∘ point i a b) q → Near π P n m (alt4 (f ∘ point i a b) q)) :
    Good (G:=fun _ : Fin 3 => ZMod p) π P n m
      (A ∘ (toSteps p).symm) (f ∘ (toSteps p).symm) := by
  intro i x y z w hx hy hz hw hc he
  obtain ⟨a,b,hu⟩ := companion i x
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

#print axioms line
end Cyclic.Orders.Joint.Corners
end
