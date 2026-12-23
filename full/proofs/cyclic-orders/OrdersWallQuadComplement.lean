import OrdersWallQuadPanel

/-! For the fixed third axis the two changes can be read
on its actual complementary domain in either order. -/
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

lemma active (x : Point (ZMod p)) (hx : M.S x) (l : Fin 3) :
    faces M l (companion l x) :=
  ⟨entry l x,by rw [TripleSlope.again];exact hx⟩

include H₀ in
theorem twin (hx : Quad (fun y => M.S (X₀ x₀ y)) q)
    (hy : Quad (fun y => M.S (X₀ x₁ y)) q)
    (hz : alt4 X' q = 0) (he : F₀.basis.coarse x₀ = F₀.basis.coarse x₁) :
    Killed e (Q.roleList l).U
      (alt4 (fun y => hidden M (X₀ x₀ y) l) q - alt4 (fun y => hidden M (X₀ x₁ y) l) q) := by
  have hu (x : ZMod p) (h : Quad (fun y => M.S (X₀ x y)) q) :
      Quad (fun y => faces M l (companion l (X₀ x y))) q :=
    Alternating.weaken h (fun _ hs => active _ hs _)
  have h₀ := hu _ hx
  have h₁ := hu _ hy
  have h₂ (x : ZMod p) : (fun y => hidden M (X₀ x y) l) =
      (fun y => complement M l (companion l (X₀ x y))) :=
    funext fun _ => (comp_eval _ _).symm
  rw [h₂,h₂]
  rcases H₀.across with hl|hl
  · simp only [hl] at h₀ h₁ ⊢
    exact kernel_right l h₀ h₁ hz he
  simp only [hl] at h₀ h₁ ⊢
  exact kernel_left l h₀ h₁ hz he

#print axioms twin
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
