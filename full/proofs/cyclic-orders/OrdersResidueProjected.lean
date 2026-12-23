import OrdersResidueList

/-! Read the integral matrix discrepancy in the period
group, through the same scalar multiplier and projected
homomorphism as in the state. -/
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
open Rate (density errorAt Available)
variable {B₀ v₀ m₀ a₀ T₀ c₀ R₀ : ℕ}
  {F₁ : Fresh M X' m' (2^T₀) (2^c₀)} {P₀ : Packet M (g'+e) k}
  {U : Padded.Model (Piece.mixed F₁ P₀.letter) (fun i => (P₀.letter i).sym.out) a₀ R₀}
  {W : Submodule ℝ (Vec U.d)}

open Refine (Inside Chosen tags)
open Joint.Scale (bundle)
open Joint.Preserve (Fixed Laws)
open TripleSlope (entry companion)
open NearFour.Slope (alt4 Quad)
variable {n₀ : ℕ} {B₀ : Slopes p d (Space U.B W)}

def embed (d : ℕ) (δ : Fin 3 → ℕ) : Mixed d δ →+ Float d δ :=
  AddMonoidHom.mk' cast (fun x y => by
    funext i j
    exact map_add NearFour.Anchor.realZ _ _)

variable (U W) in
def letterMap (n : ℕ) : Mixed d (dim Q) →+ Space U.B W :=
  (scaledRead U W n).comp ((AddMonoidHom.inr _ _).comp (embed d (dim Q)))

variable (U W) in
set_option maxHeartbeats 3600000 in
theorem raw_line {D₀ : Point (ZMod p) → Prop} (hD : ∀ z, D₀ z → M.S z)
    (hs : Separate3 D₀ F) (hg : ∀ i, Refine.Good X' m' D₀ i) (n : ℕ)
    (j : Fin 3) (x y : ZMod p) (q : Point (ZMod p)) (hq : Quad (D₀ ∘ point j x y) q) :
    IBox (c₀*9+(2+e)) (list (letterMap U W n)) (alt4 (raw U W n univ ∘ point j x y) q) := by
  have hz := Alternating.zero (hg j).1
    (Alternating.weaken hq (fun t h => ⟨_,h,(TripleSlope.on_line j (x,y) t).2⟩))
  have hh := Alternating.zero (Refine.on_line hs j x y) hq
  obtain ⟨v,hv,he⟩ := coarse_word (F₀:=F₁) (c:=c₀*9) (pow_mul 2 c₀ 9).ge
    (show Quad (M.S ∘ point j x y) q from Alternating.weaken hq (fun _ h => hD _ h)) hz
  rw [alt_raw,hh,← he]
  exact in_list (letterMap U W n) hv

#print axioms raw_line
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
