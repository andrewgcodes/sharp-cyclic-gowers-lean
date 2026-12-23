import OrdersPreserveTogether

/-! State for a subset of removed axes. Every retained
coefficient has both scaled complementary discrepancies
and controlled discrepancies after actual evaluation. -/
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

open Contrast (along)
open Joint.Scale (AffineAt bundle)
open Refine (Good Frame)
variable {D₀ : Point (ZMod p) → Prop} {B₀ : Slopes p d (Space U.B W)}

open Refine (Inside Chosen Obtain)
variable {s₀ n₀ b₀ v₀ m₀ : ℕ}

open Joint.Preserve (Laws GoodAt Given)
open TripleSlope (companion entry)
variable {q₀ c₀ w₀ w₁ R₁ : ℕ}

def Accepted (S : Axes) (v₀ m₀ : ℕ) :=
  ∃ (n : ℕ), 1 ≤ n ∧ n ≤ 2^m₀ ∧ ∃ (B : Slopes p d (Space U.B W)) (D₀ : Point (ZMod p) → Prop),
    (∀ z, D₀ z → M.S z) ∧ eps v₀ ≤ pr D₀ ∧ Separate3 D₀ F ∧ (∀ t, Good X' m' D₀ t) ∧
    Laws (step U.B W) m₀ D₀ F₀.basis (state U W n S B) S ∧
    (∀ i ∈ S, Chosen (bundle (step U.B W) F₀.basis.weight) m₀ D₀ i
      (Refine.column F₀.basis (B i))) ∧
    ∀ i ∈ S, Inside (step U.B W) m₀ D₀ (subtracting F₀ B i)

set_option maxHeartbeats 2800000 in
theorem start (hD : Separate3 D F)
    (hn : 1 ≤ n₀) (hm : n₀ ≤ 2^m₀) (hsub : ∀ z, D₀ z → M.S z)
    (hp : eps v₀ ≤ pr D₀)
    (hL : ∀ i, TripleSlope.Law (step U.B W) m₀ F₀.basis.fine F₀.basis.coarse
      (fun z => n₀ • residual U W z) D₀ i) :
    Accepted U W ∅ (v₀+12*m'+12) m₀ := by
  obtain ⟨T,hT,hμ,hF,hg⟩ := marked_triples (F₀:=F₀) hD hsub hp
  refine ⟨n₀,hn,hm,0,T,fun z h => hsub _ (hT z h),hμ,hF,hg,?_,by simp,by simp⟩
  intro i
  rw [GoodAt,if_neg (notMem_empty _),show state U W n₀ ∅ 0 = _ from funext (initial U W n₀ 0)]
  have hh := (hL i).mono hT (show 1 ≤ 2^0 by decide) (show 0+m₀ ≤ m₀ by omega)
  simpa only [one_smul] using hh

#print axioms start
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
