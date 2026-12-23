import OrdersCornerWordTriple

/-! A popular fourth cube and a single set of errors on
the product of the three prime cycles. The cost multiplier
is fixed before all metric, rank and scale parameters. -/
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

set_option maxHeartbeats 3200000 in
theorem four {π : E →+ V} {P : Fin d → V}
    {A : Point (ZMod p) → Prop} {f : Point (ZMod p) → V}
    (hp : eps k ≤ pr A)
    (h : ∀ i a b q, Quad (A ∘ point i a b) q → Near π P n m (alt4 (f ∘ point i a b) q)) :
    eps (k*4096) ≤ pr (fun x : Params 4 (Triple p) =>
      inside (A ∘ (toSteps p).symm) x ∧
      Near π P (fee 3+n) (fee 3+m) (alt (fun w => f ((toSteps p).symm (slot w x))))) := by
  have hh : eps k ≤ pr (A ∘ (toSteps p).symm) := hp.trans_eq
    (Ordered.pr_bij (toSteps p).symm A).symm
  rw [eps_pow]
  have ht := transfer (line h)
  rw [show 2^((3+1)*3) = (4096:ℕ) by decide] at ht
  exact (pow_le_pow_left₀ (eps_pos _).le hh 4096).trans ht

omit [AddCommGroup V] in
theorem alphabet (f : Point (ZMod p) → V) :
    (Cube.values (f ∘ (toSteps p).symm)).card ≤ (Cube.values f).card := by
  apply card_le_card
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  exact mem_image_of_mem _ (mem_univ _)

#print axioms four
#print axioms alphabet
end Cyclic.Orders.Joint.Corners
end
