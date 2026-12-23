import OrdersContrastDifference

/-! The new coefficient is small on differences in a
common coarse class in the four-fold neighbour set. All
previously peeled terms are evaluated on actual inputs. -/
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
variable {S : Axes} {a R₀ : ℕ} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))

open Contrast (along difference)

variable {D₀ : Point (ZMod p) → Prop}
   {B₀ : Slopes p d (Space U.B W)}
include H₀

set_option maxHeartbeats 3600000 in
theorem new_bound (hc : Complete F₀ g' P₀) (n : ℕ)
    (hi : i ∉ S) (hg : 3 ≤ g') (hD : ∀ z, D₀ z → M.S z)
    (hx : Quad (D₀ ∘ X₀ x₀) q) (hy : Quad (D₀ ∘ X₀ x₁) q)
    (hf : alt4 (F ∘ X₀ x₀) q = 0) (hf' : alt4 (F ∘ X₀ x₁) q = 0)
    (hz : alt4 X' q = 0) (he : F₀.basis.coarse x₀ = F₀.basis.coarse x₁)
    (hR : 0 ≤ R)
    (hb : ∀ b ∈ S, ∀ t, Quad (D₀ ∘ X₀ t) q →
      Close (step U.B W) R (along (subtracting F₀ B₀ b) X₀ q t))
    (hv : ConstantOn U W (step U.B W) h i F₀.basis.coarse
      (state U W n (insert i S) B₀) D₀) :
    Close (step U.B W) (n*2^(24*a+6)+3*(R+R)+((2^h+2^h)+(2^h+2^h)))
      (compareAt B₀ i X₀ q (F₀.basis.fine x₀ - F₀.basis.fine x₁)) := by
  have h₁ := raw_bound H₀ U W hc n (mem_insert_self i S) hg
    (Alternating.weaken hx (fun t ht => hD _ ht)) (Alternating.weaken hy (fun t ht => hD _ ht))
    hf hf' hz he
  have h₂ := Contrast.four (π:=step U.B W) (R:=(2:ℝ)^h)
    (f:=state U W n (insert i S) B₀) hx hy (fun t ht ht' =>
      hv _ _ ht ht' ((H₀.within_i _ _).trans (H₀.within_i x₁ t).symm)
        (by rw [← locate,← locate,H₀.first,H₀.first,he]))
  rw [← difference_eval (F₀:=F₀) H₀ B₀]
  apply Contrast.isolate (f:=raw U W n (insert i S)) hi (subtracting F₀ B₀)
    h₁ (add_nonneg hR hR) (fun b hb' => Contrast.pair (hb b hb' _ hx) (hb b hb' _ hy))
  simpa only [state,difference,AddMonoidHom.mk'_apply,along,alt4,Function.comp_apply,
    Pi.sub_apply,Finset.sum_apply] using h₂

#print axioms new_bound
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
