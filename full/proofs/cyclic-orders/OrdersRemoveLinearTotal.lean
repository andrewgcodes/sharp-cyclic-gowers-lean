import OrdersRemoveLinearError

/-! Combine the two transverse measurements and the
rescaled error in the original group. -/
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

namespace Le
variable {x y b c : ℕ}

theorem price (hp : 1 ≤ N) (hx : Le N x y) (hb : Le N b c) :
    Le N (charge₁ x b) (charge₁ y c) :=
  hb.add (((hx.add (fixed hp 1)).add (fixed hp 1)).mul 36)

theorem payment (hp : 1 ≤ N) (hx : Le N x y) (hb : Le N b c) (hm : Le N m₁ m₂) :
    Le N (error₁ x b m₁) (error₁ y c m₂) :=
  ((((((hx.add (fixed hp 1)).add (fixed hp 1)).mul 36).add hm).add
    (fixed hp 4)).add hb).add (fixed hp 2)

theorem next_error (hp : 1 ≤ N) (hv : Le N v₁ v₂) (hn : Le N n₁ n₂)
    (hm : Le N m₁ m₂) (ha : Le N a₁ a₂) (ht : Le N t₁ t₂) (B : ℕ) :
    Le N (nextError B v₁ n₁ m₁ a₁ t₁) (nextError B v₂ n₂ m₂ a₂ t₂) :=
  let x := first hp hv hn
  let y := later hp hv hn B
  let u := b₁ hp hv hn B
  let v := b₂ hp hv hn B
  let p := price hp x u
  let q := price hp y v
  let t := test hp hm ha
  let r := (q.add (payment hp x u t)).maximum (p.add (payment hp y v t))
  let z := (den hp (w₁ hp hv hn)).add (den hp (w₂ hp hv hn))
  let d := (hn.add ((ht.plusR 2).plusR 10)).add r
  ((z.add (p.add q)).add hm).maximum
    (((p.add q).add (comparison_bound hp hv hn hm)).maximum
      ((z.add r).maximum (z.add (((p.add q).add hm).maximum d))))

theorem gap (hp : 1 ≤ N) (hv : Le N v₁ v₂) (hn : Le N n₁ n₂)
    (hm : Le N m₁ m₂) (ha : Le N a₁ a₂) (B : ℕ) :
    Le N (needGap B v₁ n₁ m₁ a₁) (needGap B v₂ n₂ m₂ a₂) :=
  let f := fun {x y : ℕ} (h : Le N x y) =>
    ((h.mul 2000000).add hm).add (fixed hp 100)
  let g := fun {x y : ℕ} (h : Le N x y) =>
    ((((h.add (fixed hp 1)).add (fixed hp 1)).mul 48).add (test hp hm ha)).add (fixed hp 7)
  ((f (w₁ hp hv hn)).maximum (f (w₂ hp hv hn))).maximum
    ((g (first hp hv hn)).maximum (g (later hp hv hn B)))

#print axioms next_error
#print axioms gap
end Le
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
