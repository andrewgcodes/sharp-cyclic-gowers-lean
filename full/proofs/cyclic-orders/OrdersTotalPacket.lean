import OrdersTotalSample

/-! An exact total chain on a subset of the small
sampling product can be used in place of the original partial
table. The three pair coefficients are kept on their prime domain. -/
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
open Rate (density errorAt Available)
variable {v₀ m₀ a₀ T₀ c₀ R₀ : ℕ}
  {F₁ : Fresh M X' m' (2^T₀) (2^c₀)} {P₀ : Packet M (g'+e) k}
  {U : Padded.Model (Piece.mixed F₁ P₀.letter) (fun i => (P₀.letter i).sym.out) a₀ R₀}
  {W : Submodule ℝ (Vec U.d)}

open Refine (Inside Chosen tags)
open Joint.Scale (bundle)
open Joint.Preserve (Fixed Laws)
open TripleSlope (entry companion)
open NearFour.Slope (alt4 Quad)



variable (U W) in
def Linked (v m J C₀ : ℕ) :=
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2^m ∧ ∃ (B : Slopes p d (Space U.B W)) (E : Point (ZMod p) → Prop),
    (∀ z, E z → M.S z) ∧ eps (8*v) ≤ pr E ∧ Separate3 E F ∧
    (∀ i, Refine.Good X' m' E i) ∧
    (∀ i, Chosen (bundle (step U.B W) F₁.basis.weight) m E i
      (Refine.column F₁.basis (B i))) ∧
    ∃ (g : Point (Coeff d) → ℝ) (d' : ℕ) (V : Fin d' → ℝ),
      (Cube.values (g ∘ tags F₁.basis.coarse ∘ (toSteps p).symm)).card ≤ 2^(labelBits c₀ m') ∧
      d' ≤ (1+d+d)*(3*r) + U.d ∧
      (∀ x, E x → Close (step U.B W) (2^(m+3))
        (n • error U W (F x) (inputAt F₁ univ x) -
          (∑ i, subtracting F₁ B i x) - real U.B W (g (tags F₁.basis.coarse x)))) ∧
      Total.Transport C₀ (8*v) (labelBits c₀ m') E (g ∘ tags F₁.basis.coarse)
        (Corners.digits 2 t t J (c₀*9+(2+e)) (m+5)) V

set_option maxHeartbeats 4300000 in
theorem linked {J' C₀ : ℕ}
    (hT : ∀ {p n l d b : ℕ} [Fact (Nat.Prime p)],
      ∀ {A : Point (ZMod p) → Prop} {q : Point (ZMod p) → ℝ} {P : Fin d → ℝ},
        Window.Local n l A q (IBox b P) → Total.Transport C₀ n l A q b P)
    (h : LocalReturn U W v₀ m₀ J') : Linked U W v₀ m₀ J' C₀ := by
  obtain ⟨n,hn,hb,B,E,hE,hμ,hF,hg,hc,g,d',V,ha,hv,hh,hl⟩ := h
  exact ⟨n,hn,hb,B,E,hE,hμ,hF,hg,hc,g,d',V,ha,hv,hh,hT hl⟩

#print axioms linked
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
