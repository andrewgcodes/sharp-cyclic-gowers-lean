import OrdersTripleSlopeAll

/-! The last cutoff, period gap and scalar height remain
free after setting the three density thresholds. -/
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
variable {T₀ e₀ a₀ : ℕ} {F₁ : Fresh M X' m' (2^T₀) C'} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₁ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))
open Catalogue (Tested width rate count)



lemma scale_third (e m a : ℕ) (ha : 1 ≤ a) :
    third (e*a) (m*a) ≤ third e m * a := by
  unfold third second first
  simp only [add_mul,mul_assoc]
  omega

def Balanced (U : Padded.Model (Piece.mixed F₁ P₀.letter)
    (fun i => (P₀.letter i).sym.out) a R₀) (T₁ : ℕ) :=
  ∀ W : Submodule ℝ (Vec U.d), Gap U.B W (2^T₁) →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^charge e m' ∧
    ∃ S : Point (ZMod p) → Prop, (∀ z, S z → M.S z) ∧ eps (12307*third e m') ≤ pr S ∧
      ∀ i, TripleSlope.Law (step U.B W) (charge e m'+(12353*T₀+8*(3*a+1)+10))
        F₁.basis.fine F₁.basis.coarse (fun z => q • residual U W z) S i

theorem balance (hc : Complete F₁ g' P₀)
    (hr : 10*2^g' ≤ 2^Z.board.b) (hC : (2^T₀)^7 ≤ C')
    (hP : third e m' ≤ T₀) (hw : 27*T₀+4 ≤ g') (hk : 90*T₀+1 ≤ k)
    {T₁ : ℕ} (hL : 3025*T₀+8*(3*a+1)+7 ≤ T₁) :
    Balanced U T₁ := fun W hg =>
  all_axes U W hc hr hC hP hw hk hg (pow_le_pow_right₀ (by norm_num) hL)

#print axioms balance
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
