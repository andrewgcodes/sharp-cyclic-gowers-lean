import OrdersReturnLayerFixed

/-! Enlarge all budgets together without changing
the chosen domain, sheet or word. -/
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

open Cyclic.Orders.Joint.Response.Scale (room horizon)
open Gowers
open Gowers.Glue (unit)
open Return.Anchored (Plan)
open Return.Anchored.Plan (top)
variable {p n r s k n' r' s' k' : ℕ} {S : Sheet p}
    {E : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}


lemma Sheet.Bounded.mono [NeZero p] (h : S.Bounded E n r s k)
    (hn : n ≤ n') (hr : r ≤ r') (hs : s ≤ s') (hk : k ≤ k') :
    S.Bounded E n' r' s' k' := by
  have he : (2:ℕ)^n ≤ 2^n' := Nat.pow_le_pow_right (by decide) hn
  exact ⟨h.lifted.mono hn,h.clock,h.coarse_linear,
    fun t i => (h.coarse_size t i).trans (Int.ofNat_le.mpr he),
    h.pos,h.price.trans he,fun i => (h.oldOK i).mono hn (fun _ h => h),
    fun i => (h.oldRank i).trans hr,fun i => (h.newOK i).mono hn (fun _ h => h),
    fun i => (h.newRank i).trans hr,h.topRank.trans hs,h.wordRank.trans hk,
    fun y i => (h.side y i).trans he,h.alphabet.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hn _))⟩

lemma Sheet.Exact.mono (h : S.Exact E F n) (hn : n ≤ n') : S.Exact E F n' := by
  intro x hx
  obtain ⟨v,hv,he⟩ := h x hx
  exact ⟨v,hv.trans (pow_le_pow_right₀ (by norm_num) hn),he⟩

#print axioms Sheet.Bounded.mono
#print axioms Sheet.Exact.mono

end Cyclic.Orders.Joint.Response
end
