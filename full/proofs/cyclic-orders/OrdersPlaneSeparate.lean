import OrdersPlanePlans

/-! Every retained pair has an occupied completion in the
historical domain. Separate Freiman identities for the
projected scalar table therefore remain exact. -/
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



theorem restrict_table (o : Fin 6) (c : (Fin Z.board.count → ℝ) →+ G)
    (S : Point (ZMod p) → Prop) (hs : ∀ z, S z → Y.domain o z)
    (i : ℕ) (q : ℕ) :
    Separate (fun z => Joint.Plane.has S i z.1 z.2) (fun x y => q • Y.table o c x y) := by
  let Q := (Y.clocks.tasks o)
  have h₀ : ∀ x y, Joint.Plane.has S i x y →
      sndDom (Z.chosen.D ∘ Q.order) (x,y) := by
    intro x y he
    obtain ⟨b,hb⟩ := Cube.pr_exists ((eps_pos i).trans_le he)
    exact ⟨b,Y.sub _ (hs _ hb).1.1.1⟩
  have h := Q.separate
  unfold table
  constructor
  · intro x a b y z ha hb hy hz he
    rw [← smul_add,← smul_add,← map_add,← map_add]
    exact congrArg (fun v => q • c v) (h.1 x a b y z
      (h₀ _ _ ha) (h₀ _ _ hb) (h₀ _ _ hy) (h₀ _ _ hz) he)
  intro x a b y z ha hb hy hz he
  rw [← smul_add,← smul_add,← map_add,← map_add]
  exact congrArg (fun v => q • c v) (h.2 x a b y z
    (h₀ _ _ ha) (h₀ _ _ hb) (h₀ _ _ hy) (h₀ _ _ hz) he)

#print axioms restrict_table
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
