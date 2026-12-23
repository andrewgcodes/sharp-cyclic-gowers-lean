import OrdersPackFifth
import OrdersPadApply

/-! An additive encoding of all three integer blocks. The
rank of the ambient product plays no part in the growth cost. -/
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

abbrev Mixed (d : ℕ) (δ : Fin 3 → ℕ) :=
  ∀ i, Capacity.Block d (δ i)

abbrev Cells (d : ℕ) (δ : Fin 3 → ℕ) :=
  Σ i, Fin (1+d+d) × Fin (δ i)

def encode (d : ℕ) (δ : Fin 3 → ℕ) :
    Mixed d δ →+ Sharp.Z (Fintype.card (Cells d δ)) :=
  let e := (Fintype.equivFin (Cells d δ)).symm
  AddMonoidHom.mk' (fun y j => y (e j).1 (e j).2.1 (e j).2.2)
    (fun x y => by funext j;rfl)

theorem encode_inj (d : ℕ) (δ : Fin 3 → ℕ) : Function.Injective (encode d δ) := by
  intro x y he
  funext i j l
  obtain ⟨w,hw⟩ := (Fintype.equivFin (Cells d δ)).symm.surjective ⟨i,j,l⟩
  have hh := congrFun he w
  exact (congrArg (fun z : Cells d δ => x z.1 z.2.1 z.2.2) hw).symm.trans
    (hh.trans (congrArg (fun z : Cells d δ => y z.1 z.2.1 z.2.2) hw))

#print axioms encode_inj
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
