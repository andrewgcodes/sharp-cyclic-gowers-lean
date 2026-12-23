import OrdersWallQuadMatch

/-! The difference of two transverse discrepancies on
the partially peeled input is one formal symbol, with its
side bound independent of the actual fine coordinate. -/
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
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)
open Joint.Response.Alternating (Killed)
open TripleSlope (entry companion)

variable {i j l : Fin 3}

variable {F₀} {z x₀ x₁ : ZMod p} {q : Point (ZMod p)}
   {X₀ : ZMod p → ZMod p → Point (ZMod p)}
   (H₀ : Panel i j l z X₀)

variable {S : Axes}
include H₀

set_option maxHeartbeats 300000 in
theorem formal_difference (hi : i ∈ S) (hg : 3 ≤ g')
    (hx : Quad (fun y => M.S (X₀ x₀ y)) q)
    (hy : Quad (fun y => M.S (X₀ x₁ y)) q)
    (hz : alt4 X' q = 0) (he : F₀.basis.coarse x₀ = F₀.basis.coarse x₁) :
    ∃ u : Digits Q, u ∈ kernels Q (g'+e) ∧
      alt4 (inputAt F₀ S ∘ X₀ x₀) q - alt4 (inputAt F₀ S ∘ X₀ x₁) q =
        cast (symbol F₀ (fun _ => z) u (fun t => decide (t ∉ S))) := by
  obtain ⟨u,hu,h₁,h₂⟩ := twin (M:=M) (F₀:=F₀) (q:=q) (x₀:=x₀) (x₁:=x₁) H₀ hx hy hz he
  refine ⟨isolated (Q:=Q) l u,show isolated (Q:=Q) l u ∈ kernels Q (g'+e) from isolated_mem (Q:=Q) (e:=e) (g':=g') hg u hu h₂,?_⟩
  have hv : alt4 (inputAt F₀ S ∘ X₀ x₀) q l - alt4 (inputAt F₀ S ∘ X₀ x₁) q l =
      cast (singleSymbol F₀ S l z u) l :=
    matching (x₀:=x₀) (x₁:=x₁) (F₀:=F₀) (S:=S) (q:=q) H₀ u h₁
  have hi' := block_i (F₀:=F₀) (q:=q) (S:=S) H₀ hi he
  have hj := block_j (F₀:=F₀) (q:=q) (S:=S) H₀ hz x₀
  have hj' := block_j (F₀:=F₀) (q:=q) (S:=S) H₀ hz x₁
  exact triple_equal (δ:=dim Q) (d:=d) (i:=i) (j:=j) (l:=l)
    (alt4 (inputAt F₀ S ∘ X₀ x₀) q) (alt4 (inputAt F₀ S ∘ X₀ x₁) q)
    (cast (singleSymbol F₀ S l z u)) H₀.total hi' (hj.trans hj'.symm)
    (single_other (F₀:=F₀) (z:=z) (i:=i) S u H₀.distinct.2.2)
    (single_other (F₀:=F₀) (z:=z) (i:=j) S u H₀.distinct.2.1) hv

#print axioms formal_difference
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
