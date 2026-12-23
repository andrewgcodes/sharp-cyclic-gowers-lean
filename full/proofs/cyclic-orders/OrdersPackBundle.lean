import OrdersPackPrice

/-! One uniform bound for the discrepancy alphabet and the
growth relative to padding. Rank parameters enter only here. -/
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

lemma Bounds.mono {q L₁ L₂ R₁ R₂ : ℕ} {P₀ : Packet M (g'+e) k}
    (h : Bounds F₀ q L₁ R₁ P₀) (hl : L₁ ≤ L₂) (hr : R₁ ≤ R₂) :
    Bounds F₀ q L₂ R₂ P₀ := by
  obtain ⟨ha,⟨V,hV,hv⟩,⟨S,hS,hi,hs⟩⟩ := h
  exact ⟨ha,⟨V,hV.trans (Nat.pow_le_pow_right (by decide) hl),hv⟩,⟨S,hS,hi,
    fun U hU => (hs U hU).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))⟩⟩

open Board.Chosen.Clocks (total)
set_option maxHeartbeats 1800000 in
theorem bounded {G₀ R₀ q l E₀ : ℕ} (ht : 2 ≤ t) (hG : g ≤ G₀*t^b)
    (hH : H = t^b) (hR : Z.chosen.d ≤ R₀*t^(2*b+2))
    (hd : q ≤ g) (hk : k ≤ g) (ha : A*t^b ≤ g)
    (hT : total J t b ≤ 2^H) (hU : Z.chosen.d ≤ 2^H)
    (hp : 2^e < p) (hr : r ≤ 2^H) (hg : H+H+(g'+e)+1 ≤ A*t^b)
    (hc : C'^9 ≤ 2^l)
    (hE : 2 ≤ E₀) (hw : 3*r ≤ E₀*t^(b+1))
    (hm : m' ≤ E₀*t^b) (h₃ : q+(g'+e)+2 ≤ E₀*t^b)
    (h₄ : l ≤ E₀*t^b) (h₅ : k ≤ E₀*t^b) :
    let L := (constant J K G₀ R₀+12*E₀^2*E₀)*t^(3*b+2)
    ∃ P₀ : Packet M (g'+e) k, Bounds F₀ q L L P₀ := by
  obtain ⟨P₀,h⟩ := joint F₀ ht hG hH hR hd hk ha hT hU hp hr hg hc
  have hh := bound (Q:=Q) ht hE hw (F₀.lifted.size.trans hm) hm h₃ h₄ h₅
  refine ⟨P₀,h.mono F₀ ?_ ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

#print axioms bounded
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
