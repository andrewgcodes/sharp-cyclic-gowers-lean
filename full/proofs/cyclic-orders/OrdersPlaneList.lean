import OrdersPlaneRateBoth

/-! Choose the columns and scalar encoding before the period
gap. The orientation of the measurement is specified here only
for purposes of decoding the scalar table. -/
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
open NearFour.ShortGrid (Coeff)
open NearFour.Slope (Gap)
variable {r u v C N P : ℕ} {X : ZMod p → Vec d} {L : ℝ}


open Cyclic.Orders.Joint.Activation (Retraction retraction)
open Board.Chosen.Clocks (probeCost)

structure Visible (u : ℕ) where
  dim : ℕ
  X : ZMod p → Vec dim
  lifts : Lifts u X
  stable : NearFour.StableGrid u X
  visible : ∀ {B s : ℕ}, 10*((B+1)^5*s) ≤ 2^Z.board.b → ∀ o, Y.CoversWord o B s X

structure Columns (o : Fin 6) (r : ℕ) where
  list : ListData (fun e : Y.LetterAt (missing o) => e.value) H r
  enc : Retraction (Y.clocks.tasks o).q list.U

theorem columns (o : Fin 6) (hH : 2 ≤ H) (hc : w+2*n ≤ B*H)
    (hd : (B+7)*m+1 ≤ (2^H)^3) : Nonempty (Y.Columns o ((B+7)*m)) := by
  obtain ⟨d,hd,⟨V⟩⟩ := Y.short_list (missing o) hH hc hd
  let V' : ListData (fun e : Y.LetterAt (missing o) => e.value) H ((B+7)*m) :=
    ⟨V.d,V.rank.trans (Nat.mul_le_mul_left _ hd),V.U,V.D,V.pos,V.bound,
      V.source,V.realizes,V.contains⟩
  obtain ⟨c⟩ := retraction (Y.clocks.tasks o).q V'.U
  exact ⟨⟨V',c⟩⟩

def turn (o : Fin 6) := (rot (ZMod p)).trans (Y.clocks.tasks o).order

lemma turn_eq (o : Fin 6) : Y.domain o = Y.Domain ∘ Y.turn o := rfl

theorem domain_density (o : Fin 6) : eps (probeCost K t b) ≤ pr (Y.domain o) :=
  Y.corners.trans_eq (Cube.pr_equiv (Y.turn o) Y.Domain).symm

#print axioms columns
#print axioms domain_density
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
