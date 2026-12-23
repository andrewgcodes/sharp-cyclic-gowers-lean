import OrdersWallQuadSingle

/-! Reassemble the matrix from three separately proved
equalities on its components. -/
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

variable {S : Axes}
lemma triple_equal {δ : Fin 3 → ℕ} (x y w : Float d δ)
    (ht : ∀ t, t = i ∨ t = j ∨ t = l)
    (hi : x i = y i) (hj : x j = y j) (hu : w i = 0) (hv : w j = 0)
    (hl : x l - y l = w l) : x-y = w := by
  funext t
  rw [Pi.sub_apply]
  rcases ht t with h|h|h <;> subst t
  · rw [hi,sub_self,hu]
  · rw [hj,sub_self,hv]
  exact hl

include H₀ in
lemma matching (u : Coeff (Q.roleList l).d)
    (h₁ : realZ u = alt4 (fun y => hidden M (X₀ x₀ y) l) q -
      alt4 (fun y => hidden M (X₀ x₁ y) l) q) :
    alt4 (inputAt F₀ S ∘ X₀ x₀) q l - alt4 (inputAt F₀ S ∘ X₀ x₁) q l =
      cast (singleSymbol F₀ S l z u) l := by
  have hx₀ := held (F₀:=F₀) (S:=S) (q:=q) (X₀ x₀) l (H₀.third x₀)
  have hx₁ := held (F₀:=F₀) (S:=S) (q:=q) (X₀ x₁) l (H₀.third x₁)
  have hw : cast (singleSymbol F₀ S l z u) l =
      matrix (Capacity.coordinate F₀.basis z (l ∉ S)) (realZ u) := single_same S u
  erw [hx₀,hx₁,hw,h₁]
  exact (map_sub (columnMap (Capacity.coordinate F₀.basis z (l ∉ S))) _ _).symm

#print axioms matching
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
