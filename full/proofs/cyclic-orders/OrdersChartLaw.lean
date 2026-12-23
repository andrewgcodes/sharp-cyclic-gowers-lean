import OrdersChartActive

/-! A single projection suffices throughout each argument.
The averaging direction is the missing variable, hence no
loss from the number of occupied classes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Probe (allCorners incidences)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (Active missing)
open Cyclic.Orders.Joint.Pilot (Star)

open Cyclic.Orders.Joint.Activation (ListData)
open Cyclic.Orders.Joint.Catalogue (Lawful Fails)
variable {B s : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
   {π : E →+ G} {R : ℝ}

theorem lawful (o : Fin 6) (L : (Fin Z.board.count → ℝ) →+ G)
    {X : ZMod p → Vec d} (hc : Y.CoversWord o B s X)
    (hh : ∀ e : Y.LetterAt (missing o), Close π R (L e.value))
    (hs : 1 ≤ s) (D₀ : ZMod p × ZMod p → Prop) :
    Lawful π B s R (eps k) D₀ (Y.markPoint o) X (Y.imageRow o L) := by
  refine ⟨hs,?_⟩
  intro q hw
  let P := Fails π R D₀ (Y.markPoint o) X (Y.imageRow o L) q
  change pr (fun z : ZMod p × ZMod p => P (z.1,z.2)) ≤ _
  rw [Cube.pr_pair (fun a c => P (a,c))]
  apply Law.avg_of_le
  intro a _
  let S := Star (Y.E ∘ (Y.clocks.tasks o).order) a (q.ends,q.weights)
  by_cases hr : eps k ≤ pr S
  · apply le_trans _ (eps_pos k).le
    rw [pr,Law.probability]
    apply Law.avg_of_le
    intro c _
    split
    · rename_i h
      obtain ⟨_,hu,he,hne⟩ := h
      obtain ⟨e,he'⟩ := Y.read_letter o L hc q hw he a c hu hr
      exact (hne (he'.symm ▸ hh e)).elim
    exact le_rfl
  apply le_trans _ (lt_of_not_ge hr).le
  apply Cube.pr_mono
  intro c h i
  exact (h.2.1 i).1.1.1

#print axioms lawful
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
