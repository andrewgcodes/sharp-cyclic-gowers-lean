import OrdersTrimSlopeScale

/-! The order of the rate choices separates the density
and multiplier costs from the later error and gap costs. -/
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

def priorLevel (v n w w' : ℕ) := otherMass v n w w'
def comparisons (v n w w' m : ℕ) := Preserve.bound w w' v n m
def testBits (m a : ℕ) := m+24*a+6
def newMass (v n w w' b c : ℕ) := mass₂ (priorLevel v n w w') b c
def totalOrder (v n w w' b c : ℕ) :=
  otherDen w w' + charge₂ (priorLevel v n w w') b c

def newError (v n w w' b c m a t : ℕ) :=
  let p := priorLevel v n w w'
  let r := error₂ p b c (testBits m a)
  let q := charge₂ p b c
  let z := otherDen w w'
  max (z+q+m)
    (max (q+comparisons v n w w' m)
      (max (z+r) (z+max (q+m) (Joint.Scale.testCost n t r))))

structure Schedule (p d r n K' C' v w w' b c m a : ℕ) [NeZero p] (L : ℝ) : Prop where
  current : (Joint.Chart.Data.laterBase w)^7 ≤ C'
  large : 2*(v+1+4*n)+3 ≤ w
  next : (Joint.Chart.Data.laterBase w')^7 ≤ C'
  larger : 2*(Preserve.loss v w n+1+4*n)+3 ≤ w'
  far : 2^(2000000*w+m+100) ≤ L
  farther : 2^(2000000*w'+m+100) ≤ L
  first : Permit p d r n K' C' (priorLevel v n w w') b (testBits m a) L
  second : Permit p d r n K' C' (mass₁ (priorLevel v n w w') b) c (testBits m a) L

lemma increase_error (v n w w' b c m a t : ℕ) :
    let p := priorLevel v n w w'
    let r := error₂ p b c (testBits m a)
    let q := charge₂ p b c
    let z := otherDen w w'
    let M := newError v n w w' b c m a t
    z+q+m ≤ M ∧ q+comparisons v n w w' m ≤ M ∧ z+r ≤ M ∧
      z+max (q+m) (Joint.Scale.testCost n t r) ≤ M :=
  ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

#print axioms increase_error
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
