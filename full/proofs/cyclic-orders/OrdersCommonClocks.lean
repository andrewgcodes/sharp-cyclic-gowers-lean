import OrdersCommonFinish

/-! The final pilot and the reference density exponents are
independent of the bit horizon for the relation set. -/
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

open Scale (room horizon density)

set_option maxHeartbeats 500000 in
theorem anchor (b : ℕ) (hb : 1 ≤ b) (C L : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ W A : ℕ, ∃ J N : ℕ, 1 ≤ J ∧
    ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
      {G : ℕ} (T : ℕ),
      (2^(t^b))^2 < p → 2^(T*t^b+1) ≤ p → 2^(probeCost K t b+1) ≤ p →
    ∀ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b) (W*t^b)
      (horizon T (room C W A (draws b))*t^b) (draws b) G D F,
      Nonempty (Z.Anchored (T*t^b) (room C W A (draws b)) J K t b) := by
  obtain ⟨K,hK,H⟩ := Board.Chosen.Clocks.six b hb (density C L) (draws b)
  obtain ⟨M,hM⟩ := Scale.large_clock C (draws b)
  refine ⟨K,hK,fun W A => ?_⟩
  let B := room C W A (draws b)
  obtain ⟨J,N,hJ,H'⟩ := H B
  refine ⟨J,max N M,hJ,fun t ht hn => ?_⟩
  intro p _ D F G T hp hp' hp'' Z
  have h₀ : t ≤ t^b := Nat.le_self_pow (Nat.ne_of_gt hb) _
  have hH : 1 ≤ t^b := (Nat.le_succ 1).trans (ht.trans h₀)
  obtain ⟨V,hg,⟨X⟩⟩ := Z.space_bounds (A:=B) (T:=T) (b:=b) (t:=t) ht (hM _ ((le_of_max_le_right hn).trans h₀)) hp'
  have hR := (radius_ge (horizon T B*t^b+(t^b+1)+1) (T*t^b) (t^b)).2
  have hR' : 3*((2:ℝ)^(T*t^b+1)*(2^(Z.board.length+(t^b+1)+1+1)+
      2^(Z.board.length+(t^b+1)+1+1))) ≤ radius (horizon T B*t^b+(t^b+1)+1) (T*t^b) (t^b) := by
    rw [Z.relations]
    exact hR
  obtain ⟨hd,hb',_⟩ := Scale.room_le C W A (draws b) hH
  have hc := (eps_le (Scale.density_le C L hH)).trans Z.density
  obtain ⟨P,hP,he,hY⟩ := H' t ht (le_of_max_le_left hn) (B:=Z.board) (Q:=Z.chosen) (W:=V) (k:=T*t^b) Z.copies hp
    (by rw [Z.copies,Z.ordinary]; exact hd) (by rw [Z.words,Z.ordinary]; exact hb') hc hg hR' hp' X
  exact Z.finish_anchor hg X P hp'' hP he hY (Scale.fits_clock T B hH).2.2

#print axioms anchor
end Cyclic.Orders.Joint.Response
end
