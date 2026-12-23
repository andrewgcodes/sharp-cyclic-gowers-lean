import OrdersWallQuadBlocks

/-! A single surviving mixed direction is an allowed
formal letter, even when its fine multiplier is absent. -/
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

def isolated (l : Fin 3) (u : Coeff (Q.roleList l).d) : Digits Q :=
  Pi.single l u

lemma isolated_mem (hg : 3 ≤ g') (u : Coeff (Q.roleList l).d)
    (hu : ∀ j, (u j).natAbs ≤ 2^(3+e)) (hz : ev (Q.roleList l).U u = 0) :
    isolated (Q:=Q) l u ∈ kernels Q (g'+e) := by
  rw [kernels_iff]
  constructor
  · intro i j
    by_cases hi : i=l
    · subst i
      rw [isolated,Pi.single_eq_same]
      exact (hu j).trans (Nat.pow_le_pow_right (by decide) (by omega))
    simp [isolated,Pi.single_eq_of_ne hi]
  intro i
  by_cases hi : i=l
  · subst i
    rwa [isolated,Pi.single_eq_same]
  simp [isolated,Pi.single_eq_of_ne hi,ev]

def singleSymbol (F₀ : Fresh M X' m' K' C') (S : Axes) (l : Fin 3)
    (z : ZMod p) (u : Coeff (Q.roleList l).d) :=
  symbol F₀ (fun _ => z) (isolated (Q:=Q) l u) (fun i => decide (i ∉ S))

lemma single_same (S : Axes) (u : Coeff (Q.roleList l).d) :
    cast (singleSymbol F₀ S l z u) l =
      matrix (Capacity.coordinate F₀.basis z (l ∉ S)) (realZ u) := by
  funext k₁
  change realZ (Capacity.coordinate F₀.basis z (decide (l ∉ S) = true) k₁ •
    isolated (Q:=Q) l u l) = Capacity.coordinate F₀.basis z (l ∉ S) k₁ • realZ u
  rw [isolated,Pi.single_eq_same,decide_eq_true_eq,map_zsmul]

lemma single_other (S : Axes) (u : Coeff (Q.roleList l).d) (hi : i ≠ l) :
    cast (singleSymbol F₀ S l z u) i = 0 := by
  funext k₁
  change realZ (Capacity.coordinate F₀.basis z (decide (i ∉ S) = true) k₁ •
    isolated (Q:=Q) l u i) = 0
  rw [isolated,Pi.single_eq_of_ne hi,smul_zero,map_zero]

#print axioms isolated_mem
#print axioms single_same
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
