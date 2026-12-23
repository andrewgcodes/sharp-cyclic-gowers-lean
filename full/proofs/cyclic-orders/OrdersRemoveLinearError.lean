import OrdersRemoveLinearMass

/-! The comparison errors have the same scale law. These
bounds are applied after the final chart base is chosen. -/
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
variable {x y u v b c : ℕ}

theorem plusR (h : Le N x y) (c : ℕ) : Le N (x*c) (y*c) := by
  rw [mul_comm x,mul_comm y]
  exact h.mul c

theorem den (hp : 1 ≤ N) (hx : Le N x y) :
    Le N (Preserve.den x) (Preserve.den y) :=
  (hx.mul 1040706).add (fixed hp 12)

theorem test (hp : 1 ≤ N) (hm : Le N m₁ m₂) (ha : Le N a₁ a₂) :
    Le N (testBits m₁ a₁) (testBits m₂ a₂) :=
  (hm.add (ha.mul 24)).add (fixed hp 6)

theorem err (hp : 1 ≤ N) (hw : Le N x y) (hv : Le N v₁ v₂)
    (hn : Le N n₁ n₂) (hm : Le N m₁ m₂) :
    Le N (Preserve.errorCost x v₁ n₁ m₁) (Preserve.errorCost y v₂ n₂ m₂) :=
  let f := fixed hp
  let t := (((hw.mul 1500000).add hm).add (f 50))
  let q := (((hv.add (f 1)).mul 12).add hn).add (f 12)
  (((((hn.add hm).add ((hw.mul 94).mul 20)).add (den hp hw)).add t).add (f 2)).maximum
    (((((((((hv.mul 2).add (f 1)).mul 3).add hm).add (f 3)).add hn).add (q.mul 20)).add (f 10)).add
      (f 1))

theorem comparison_bound (hp : 1 ≤ N) (hv : Le N v₁ v₂)
    (hn : Le N n₁ n₂) (hm : Le N m₁ m₂) :
    Le N (comparisons v₁ n₁ (prev₁ v₁ n₁) (prev₂ v₁ n₁) m₁)
      (comparisons v₂ n₂ (prev₁ v₂ n₂) (prev₂ v₂ n₂) m₂) :=
  let r := w₁ hp hv hn
  let s := w₂ hp hv hn
  let u := den hp r
  let v := den hp s
  ((u.add v).add (hm.add (fixed hp 1))).maximum
    ((v.add (err hp r (hv.add (fixed hp 1)) hn hm)).maximum
      (u.add (err hp s ((loss hp hv hn r).add (fixed hp 1)) hn hm)))

#print axioms err
#print axioms comparison_bound
end Le
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
