import OrdersWallLegal

/-! With one side held fixed, the matrix operation is
additive in the other side. These two identities cover the
moving block and both complementary blocks. -/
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


namespace Plan
variable {Y}
open Cyclic.Orders.Joint.Scale (paired density pairCost pairError AffineAt Budget
    remaining cutoffBits metricBits totalBits errorBits secondCost)
variable {m₁ m₂ l₀ i₀ : ℕ}
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
variable {v' P' N' : ℕ} (Q : Y.Plan u v P N r ((2:ℝ)^l₀))
open Align (Includes Clock)
variable {Q} {e : ℕ} {T : Joint.Chart.Data u (2^N) C Q.visible.X} (M : Q.Tables e T)
open Denom.Exact (ev)
open Joint.Activation (outer)
variable {M} {m' K' C' g' : ℕ} {X' : ZMod p → Vec d}
  (F₀ : Fresh M X' m' K' C')
open Joint.Capacity (repeats)
variable {h : ℕ}

namespace Packet
open NearFour.Anchor (realZ)
open NearFour.Slope (Rep read)
open Joint.Drift (project)
variable {δ : Fin 3 → ℕ} {a R₀ : ℕ}

abbrev FloatBlock (d l : ℕ) := Fin (1+d+d) → Vec l

def matrix (x : Capacity.Row d) (y : Vec l) : FloatBlock d l := fun j => x j • y

def rowMap (y : Vec l) : Capacity.Row d →+ FloatBlock d l :=
  AddMonoidHom.mk' (fun x => matrix x y)
    (fun x z => by funext i;exact add_smul (x i) (z i) _)

def columnMap (x : Capacity.Row d) : Vec l →+ FloatBlock d l :=
  AddMonoidHom.mk' (matrix x)
    (fun y z => by funext i;exact smul_add (x i) y z)

omit [Fact (Nat.Prime p)] in
theorem moving (q : Pairs p) (x : ZMod p → Capacity.Row d) (y : Vec l)
    (h : Slots q.ends q.weights x = 0) (a : Capacity.Row d) :
    Slots q.ends q.weights (fun t => matrix (x t) y) =
      (fun j => realZ (outer a (0 : Coeff l) j)) := by
  change eval (fun i => rowMap y ((x ∘ q.ends) i)) q.weights = _
  rw [Menu.eval_map,show eval (x ∘ q.ends) q.weights = 0 from h,map_zero]
  funext j
  rw [outer,smul_zero,map_zero]
  rfl

omit [Fact (Nat.Prime p)] in
theorem fixed (q : Pairs p) (x : Capacity.Row d) (y : ZMod p → Vec l)
    {z : Coeff l} (h : ∀ j, (z j:ℝ) = Slots q.ends q.weights y j) :
    Slots q.ends q.weights (fun t => matrix x (y t)) =
      (fun j => realZ (outer x z j)) := by
  change eval (fun i => columnMap x ((y ∘ q.ends) i)) q.weights = _
  have he : eval (y ∘ q.ends) q.weights = realZ z := (funext h).symm
  rw [Menu.eval_map,he]
  funext j
  change x j • realZ z = realZ (x j • z)
  rw [map_zsmul]

omit [Fact (Nat.Prime p)] in
lemma block (q : Pairs p) (f : ZMod p → Float d δ) (i : Fin 3) :
    Slots q.ends q.weights f i = Slots q.ends q.weights (fun t => f t i) := by
  simp only [Slots,eval,Finset.sum_apply,Pi.smul_apply,Function.comp_apply]

#print axioms moving
#print axioms fixed
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
