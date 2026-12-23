import OrdersActivatedRelation
import OrdersProbeThree

/-! A reading close to the three generated subgroups now has a
finite real alphabet. The witness uses the same quotient, gap,
seed, lists, and reference labels. -/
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

open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Probe (Net allRelations tolerance allCorners)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost total bits)

open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Probe (generated)
namespace Return.Anchored

variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
  {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
  {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)

def relations (i : Fin 3) :=
  allRelations Z.chosen i Y.c Y.a (localError g H) (Y.pair.S i) (A*t^b)

def group (i : Fin 3) := generated (Y.relations i)

def error (H A J t b g : ℕ) :=
  let L := tolerance H (A*t^b) (localError g H)
  (total J t b:ℝ)*(L+L)

theorem count {X : Type} (f : X → ℝ) (B : ℝ) (q : ℕ)
    (hf : ∀ z, ∃ y : Fin 3 → Space Z.chosen.U Y.W,
      (∀ i, y i ∈ Y.group i) ∧
      Close (step Z.chosen.U Y.W) B (real Z.chosen.U Y.W (f z)-(y 0+y 1+y 2)))
    (hq : let R := error H A J t b g; (B+(R+R+R))+(B+(R+R+R))+Z.chosen.d*radius (g+(H+1)+1) k H ≤ 2^q) :
    ∃ T : Finset ℝ, T.card ≤ 2^(3*bits J K t b+(q+2)*Z.chosen.d) ∧ ∀ z, f z ∈ T := by
  rw [show 3*bits J K t b = bits J K t b+bits J K t b+bits J K t b by omega]
  exact Probe.three _ Y.relations Y.images Y.gap f hf hq

#print axioms count
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
