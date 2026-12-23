import OrdersGainRead

/-! Only the number of sums of bounded length on a
small product remains in this implication. The word depends on
the coarse tuple, and all coefficients work on a common domain. -/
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
def IntegerReturn (v m k₀ s₀ : ℕ) :=
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2^m ∧ ∃ (B : Slopes p d (Space U.B W)) (E : Point (ZMod p) → Prop),
    (∀ z, E z → M.S z) ∧ eps v ≤ pr E ∧ Separate3 E F ∧
    (∀ i, Refine.Good X' m' E i) ∧
    (∀ i, Chosen (bundle (step U.B W) F₁.basis.weight) m E i
      (Refine.column F₁.basis (B i))) ∧
    ∃ a ≤ k₀, ∃ (V : Fin a → ℝ) (z : Point (Coeff d) → Fin a → ℤ),
      (∀ y i, (z y i).natAbs ≤ 2^s₀) ∧
      (Cube.values (z ∘ tags F₁.basis.coarse)).card ≤ 2^(labelBits c₀ d) ∧
      ∀ x, E x → Close (step U.B W) (2^(m+3))
        (n • error U W (F x) (inputAt F₁ univ x) -
          (∑ i, subtracting F₁ B i x) - real U.B W (ev V (z (tags F₁.basis.coarse x))))

set_option maxHeartbeats 4100000 in
theorem integer_return {J' k₀ s₀ t₀ : ℕ} (h : LocalReturn U W v₀ m₀ J')
    (hs : 1 ≤ s₀) (hk : k₀+1 ≤ 2^s₀)
    (hcount : ∀ d' ≤ (1+d+d)*(3*r)+U.d,
      Gain.Counts (8*v₀) (labelBits c₀ m') d' (Corners.digits 2 t t J' (c₀*9+(2+e)) (m₀+5))
        k₀ s₀ t₀) :
    IntegerReturn U W (t₀+s₀+(8*v₀+3)) m₀ k₀ s₀ := by
  obtain ⟨n,hn,hb,B,E,hE,_,hF,hg,hc,g,d',V,_,hv,hh,hl⟩ := h
  obtain ⟨a,ha,V',z,hz,hμ⟩ := Gain.recover (hcount d' hv) hs hk hl
  let A := fun x => E x ∧ g (tags F₁.basis.coarse x) = ev V' (z (g (tags F₁.basis.coarse x)))
  have hi (x) (hx : A x) : E x := hx.1
  refine ⟨n,hn,hb,B,A,fun x hx => hE x (hi x hx),hμ,hF.restrict hi,
    fun i => (hg i).restrict hi,?_,a,ha,V',z ∘ g,fun y => hz _,Refine.image_size _ _,?_⟩
  · intro i
    simpa only [one_smul] using (hc i).move hi (show 1 ≤ 2^0 by decide) (show 0+m₀ ≤ m₀ by omega)
  intro x hx
  change Close _ _ (_ - real U.B W (ev V' (z (g (tags F₁.basis.coarse x)))))
  rw [← hx.2]
  exact hh x hx.1

#print axioms integer_return
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
