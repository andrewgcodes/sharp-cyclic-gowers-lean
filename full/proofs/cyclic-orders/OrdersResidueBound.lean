import OrdersResidueInteger

/-! The constant row and both blocks are priced at the
coarse scale. No norm of a fine coordinate is used. -/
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
open Refine (Inside Chosen tags)
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)
open TripleSlope (entry companion)
open Alternating (zero_included weaken)
variable {i j : Fin 3} {y z : ZMod p} {q₀ : Point (ZMod p)}
variable {F₀}

lemma digit_bound {c : ℕ} (hc : C'^9 ≤ 2^c) (x : ZMod p) (j : Fin (1+d+d)) :
    (Capacity.coordinate F₀.basis x False j).natAbs ≤ 2^c := by
  unfold Capacity.coordinate Capacity.pack
  cases j using Fin.addCases with
  | left j =>
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left,Fin.append_left]
      simpa using (Nat.one_le_pow c 2 (by decide))
    | right j => simp
  | right j =>
    rw [Fin.append_right]
    have hz := F₀.basis.parts.large x j
    rw [Int.abs_eq_natAbs] at hz
    exact (Int.ofNat_le.mp hz).trans hc

set_option maxHeartbeats 2200000 in
theorem coarse_word {c : ℕ} (hc : C'^9 ≤ 2^c)
    (hy : Quad (M.S ∘ point j y z) q₀) (hz : alt4 X' q₀ = 0) :
    ∃ v : Mixed d (dim Q), (∀ i r k, (v i r k).natAbs ≤ 2^(c+(2+e))) ∧
      cast v = alt4 (inputAt F₀ univ ∘ point j y z) q₀ := by
  choose v hv u hu using fun i => line_integer (F₀:=F₀) i hy hz
  let w : Mixed d (dim Q) :=
    fun i => outer (Capacity.coordinate F₀.basis (u i) False) (v i)
  refine ⟨w,?_,?_⟩
  · intro i r k
    change (Capacity.coordinate F₀.basis (u i) False r * v i k).natAbs ≤ _
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (digit_bound (F₀:=F₀) hc _ _) (hv _ _)
  funext i
  rw [hu]
  funext r
  change realZ (Capacity.coordinate F₀.basis (u i) False r • v i) = _
  rw [map_zsmul]
  rfl

#print axioms coarse_word
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
