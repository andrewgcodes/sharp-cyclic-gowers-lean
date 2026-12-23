import OrdersWallExtend

/-! Both the measured value and the residues have the
same bounded representative after projecting short periods. -/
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
open NearFour.Anchor (realZ)
open NearFour.Slope (Rep read)
open Joint.Drift (project)
variable {δ : Fin 3 → ℕ} {a R₀ : ℕ}
variable {f : I → ℝ} {y : I → Mixed d δ} (U : Padded.Model y f a R₀)
  (W : Submodule ℝ (Vec U.d))

def readout : Float d δ →ₗ[ℝ] Vec U.d :=
  LinearMap.pi (fun j => extend (U.L j))

def pairValue (x : ℝ) (v : Float d δ) : NearFour.Slope.Y U.d :=
  (U.D • x,readout U v)

def error (x : ℝ) (v : Float d δ) :=
  project U.B W (pairValue U x v)

omit [Fintype I] in
theorem representative (i : I) :
    Rep U.B W (U.v i) (pairValue U (f i) (cast (y i))) := by
  refine ⟨(U.output i).symm,0,W.zero_mem,?_⟩
  rw [add_zero]
  intro j
  have h := U.residue i j
  rw [← sub_eq_zero,← map_sub] at h
  change ((U.v i j - U.L j (y i) : ℝ) : UnitAddCircle) = 0 at h
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul,mul_one] at hz
  refine ⟨z,?_⟩
  change U.v i j - extend (U.L j) (cast (y i)) = _
  rw [extend_cast]
  exact hz.symm

omit [Fintype I] in
theorem letter_close (i : I) :
    Close (step U.B W) (2^(24*a+6)) (error U W (f i) (cast (y i))) := by
  refine ⟨U.v i,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_,
    (Drift.equality _ _).mpr (representative U W i)⟩
  intro j
  rw [Real.norm_eq_abs]
  exact U.bound i j

omit [Fintype I] in
theorem long (L : ℝ) (hl : 0 ≤ L) :
    ∃ W : Submodule ℝ (Vec U.d), Gap U.B W L ∧ Nonempty (Rectify.Long (step U.B W) L) := by
  obtain ⟨W,h⟩ := NearFour.Slope.gap U.B hl
  exact ⟨W,h,Rectify.from_gap h⟩

#print axioms representative
#print axioms letter_close
#print axioms long
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
