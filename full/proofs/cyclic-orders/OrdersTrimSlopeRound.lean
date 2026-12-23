import OrdersTrimSlopeSchedule

/-! One full removal. Fit the other two directions, take
the two projected estimates on that restricted set, then
place all statements at the common final scale. -/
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

variable {N₀ : ℕ} {F₁ : Fresh M X' m' (2^N₀) C'} {z x₀ x₁ : ZMod p} {q : Point (ZMod p)}
   {X₀ : ZMod p → ZMod p → Point (ZMod p)}
   (H₀ : Panel i j l z X₀)
variable {S : Axes} {a R₀ : ℕ} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₁ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))

open Contrast (along)
open Joint.Scale (AffineAt bundle)
open Refine (Good Frame)
variable {D₀ : Point (ZMod p) → Prop} {B₀ : Slopes p d (Space U.B W)}

open Refine (Inside Chosen Obtain)
variable {s₀ n₀ b₀ v₀ m₀ : ℕ}

open Joint.Preserve (Laws GoodAt Given)
variable {U W} {c₀ w₀ w₁ : ℕ}

set_option maxHeartbeats 6800000 in
theorem Accepted.peel (H₁ : Accepted U W S v₀ m₀) (hi : i ∉ S)
    (hc : Complete F₁ g' P₀) (hg : 3 ≤ g') (hl : Gap U.B W L)
    (hy : Schedule p d U.d m' (2^N₀) C' v₀ w₀ w₁ b₀ c₀ m₀ a L) :
    Accepted U W (insert i S) (newMass v₀ m' w₀ w₁ b₀ c₀)
      (newError v₀ m' w₀ w₁ b₀ c₀ m₀ a N₀) := by
  obtain ⟨n,hn,hn',B₀,D₀,hD,hμ,hF,hg₀,hL,hpair,hint⟩ := H₁
  obtain ⟨f,b,hf,hh⟩ := modify hi hD hF hg₀ hL hint
  let B := corrected U W B₀ f n i
  have hp (j) (hj : j ∈ S) :
      Chosen (bundle (step U.B W) F₁.basis.weight) m₀ D₀ j
        (Refine.column F₁.basis (B j)) := by
    have hji : j ≠ i := by intro e; exact hi (e ▸ hj)
    unfold B
    rw [corrected,Function.update_of_ne hji]
    exact hpair j hj
  obtain ⟨q,hq,hq',T₀,hT,hμ₀,h₁⟩ := maintain hi (hg₀ i) hL hf hμ hl
    hy.current hy.large hy.next hy.larger hy.far hy.farther
  have hcost : FitsCost n a m₀ (m₀+1) (testBits m₀ a) :=
    fitsCost hn' le_rfl (by unfold testBits;omega) (by unfold testBits;omega)
  let p₀ := priorLevel v₀ m' w₀ w₁
  let r₀ := error₂ p₀ b₀ c₀ (testBits m₀ a)
  obtain ⟨c,hc₀,hc₁,D₁,hD₁,hμ₁,he,hinside,_⟩ := (hh.restrict hT).step_both hc hg hcost
    hμ₀ hl hy.first hy.second (Joint.Scale.evaluation_cost F₁.lifted.size N₀ r₀)
  obtain ⟨ht₀,ht₁,ht₂,ht₃⟩ := increase_error v₀ m' w₀ w₁ b₀ c₀ m₀ a N₀
  have hqc := (Nat.mul_le_mul hq' hc₁).trans_eq (pow_add ..).symm
  have hDD : ∀ z, D₁ z → D₀ z := fun z h => hT z (hD₁ z h)
  refine ⟨(q*c)*n,Nat.mul_pos (Nat.mul_pos hq hc₀) hn,
    (Nat.mul_le_mul hqc hn').trans ((pow_add ..).ge.trans
      (Nat.pow_le_pow_right (by decide) ht₀)),(q*c) • B,D₁,fun z h => hD z (hDD z h),
    hμ₁,hF.restrict hDD,fun j => (hg₀ j).restrict hDD,move_laws h₁ hD₁ hc₁ ht₁,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with hji|hmem
    · subst j
      rw [mul_smul]
      exact move_pair he (fun _ => id) hq' ht₂
    exact move_pair (hp j hmem) hDD hqc ht₀
  intro j hj
  rw [mul_smul]
  exact move_internal (hinside j hj) (fun _ => id) hq' ht₃

#print axioms Accepted.peel
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
