import OrdersRemoveRun

/-! Compare the bit budgets at two scales. Positive
constants, sums, maxima and multiplication by fixed
parameters all preserve the same inequality. -/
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
namespace Rate
variable {a₁ a₂ v₁ v₂ n₁ n₂ m₁ m₂ t₁ t₂ N : ℕ}

def Le (N x y : ℕ) : Prop := x ≤ y*N

namespace Le
variable {x y u v : ℕ}

theorem fixed (h : 1 ≤ N) (c : ℕ) : Le N c c := Nat.le_mul_of_pos_right _ h
theorem same (c N : ℕ) : Le N (c*N) c := le_rfl
theorem add (hx : Le N x y) (hu : Le N u v) : Le N (x+u) (y+v) :=
  (Nat.add_le_add hx hu).trans_eq (Nat.add_mul y v N).symm
theorem mul (hx : Le N x y) (c : ℕ) : Le N (c*x) (c*y) :=
  (Nat.mul_le_mul_left c hx).trans_eq (Nat.mul_assoc c y N).symm
theorem maximum (hx : Le N x y) (hu : Le N u v) : Le N (max x u) (max y v) :=
  max_le ((show x ≤ y*N from hx).trans (Nat.mul_le_mul_right _ (le_max_left y v)))
    ((show u ≤ v*N from hu).trans (Nat.mul_le_mul_right _ (le_max_right y v)))

theorem loss {w₁ w₂ : ℕ} (hp : 1 ≤ N)
    (hv : Le N v₁ v₂) (hn : Le N n₁ n₂) (hw : Le N w₁ w₂) :
    Le N (Preserve.loss v₁ w₁ n₁) (Preserve.loss v₂ w₂ n₂) :=
  ((hv.add (fixed hp 1)).add ((hw.mul 1040706).add (fixed hp 12))).add
    (((hw.mul 1040746).add (fixed hp 13)).add
      ((((hv.add (fixed hp 1)).add (hn.mul 4)).mul 2).add (fixed hp 1)))

theorem mass {b₁ b₂ : ℕ} (hp : 1 ≤ N) (hv : Le N v₁ v₂) (hb : Le N b₁ b₂) :
    Le N (mass₁ v₁ b₁) (mass₁ v₂ b₂) :=
  let h₂ := (hv.add (fixed hp 1)).add (fixed hp 1)
  ((hv.add (fixed hp 1)).add (hb.add (h₂.mul 36))).add
    ((hb.add h₂).add ((hb.mul 2).add (fixed hp 4)))

#print axioms loss
#print axioms mass
end Le
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
