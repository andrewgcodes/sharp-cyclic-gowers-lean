import OrdersBothPass

/-! Fix a common size before choosing a projection or a
multiplier. The same error bound works for both directions. -/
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

def charge₁ (v b : ℕ) := b+36*(v+1+1)
def mass₁ (v b : ℕ) := v+1+charge₁ v b+(b+(v+1+1)+(2*b+4))
def error₁ (v b m : ℕ) := 36*(v+1+1)+m+4+b+2

structure Permit (p d r m' K' C' v₀ b₀ m₀ : ℕ) [NeZero p] (L : ℝ) : Prop where
  two : 2 ≤ K'
  level : K'^7 ≤ C'
  blocks : 1000*d ≤ K'
  scale : 2^(12*(v₀+1+1))+1 ≤ K'
  width : 2^m' ≤ K'
  gap : 2^(48*(v₀+1+1)+m₀+7) ≤ L
  affine : AffineAt (v₀+1+1) b₀ p
  target : d*r ≤ 2^(48*(v₀+1+1))

def FitsCost (n₀ a s₀ h m₀ : ℕ) :=
  (n₀:ℝ)*2^(24*a+6)+3*(2^s₀+2^s₀)+((2^h+2^h)+(2^h+2^h)) ≤ 2^(m₀+4)

lemma fitsCost {v₁ : ℕ} (hn : n₀ ≤ 2^v₁) (hv : v₁+24*a+6 ≤ m₀)
    (hs : s₀ ≤ m₀) (hh : h ≤ m₀) : FitsCost n₀ a s₀ h m₀ := by
  have he : (n₀:ℝ)*2^(24*a+6) ≤ 2^m₀ := by
    apply (mul_le_mul_of_nonneg_right (show (n₀:ℝ) ≤ 2^v₁ by exact_mod_cast hn)
      (by positivity : (0:ℝ) ≤ 2^(24*a+6))).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
  have hw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh
  rw [FitsCost,pow_add _ m₀]
  linarith only [he,hu,hw,show (0:ℝ)<2^m₀ by positivity]

#print axioms fitsCost
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
