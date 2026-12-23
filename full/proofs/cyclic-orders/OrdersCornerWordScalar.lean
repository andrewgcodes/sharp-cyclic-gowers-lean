import OrdersCornerWordExact

/-! The real fourth differences and all scaled pairs are
retained for the same coarse representative on the same domain. -/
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

open Joint.Corners (scalar)
variable (U W) in
def ScalarReturn (v m J : ℕ) :=
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2^m ∧ ∃ (B : Slopes p d (Space U.B W)) (E : Point (ZMod p) → Prop),
    (∀ z, E z → M.S z) ∧ eps (8*v) ≤ pr E ∧ Separate3 E F ∧
    (∀ i, Refine.Good X' m' E i) ∧
    (∀ i, Chosen (bundle (step U.B W) F₁.basis.weight) m E i
      (Refine.column F₁.basis (B i))) ∧
    ∃ (g : Point (Coeff d) → ℝ) (d' : ℕ) (V : Fin d' → ℝ),
      (Cube.values (g ∘ tags F₁.basis.coarse ∘ (toSteps p).symm)).card ≤ 2^(3*((c₀*9+2)*d)) ∧
      d' ≤ (1+d+d)*(3*r) + U.d ∧
      (∀ x, E x → Close (step U.B W) (2^(m+3))
        (n • error U W (F x) (inputAt F₁ univ x) -
          (∑ i, subtracting F₁ B i x) - real U.B W (g (tags F₁.basis.coarse x)))) ∧
      (∀ j x y q, Quad (E ∘ point j x y) q →
        IBox (Corners.digits 2 t t J (c₀*9+(2+e)) (m+5)) V
          (alt4 ((g ∘ tags F₁.basis.coarse) ∘ point j x y) q)) ∧
      Corners.words (8*v*4096) (Corners.size t t J (c₀*9+(2+e)) (m+5)) V
        (E ∘ (toSteps p).symm) (g ∘ tags F₁.basis.coarse ∘ (toSteps p).symm)

set_option maxHeartbeats 3800000 in
theorem read_coarse {J : ℕ} (hw : Gap U.B W (2^J)) (hr : R₀ ≤ 2^t)
    (hd : (1+m'+m')*(3*r) ≤ 2^t) (h : CoarseReturn U W v₀ m₀) :
    ScalarReturn U W v₀ m₀ J := by
  obtain ⟨n,hn,hb,B,E,hE,hμ,hF,hg,hc,g,d',V,hc',hv,hh,hl⟩ := h
  have hd' := hv.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.add_le_add_left F₁.lifted.size 1) F₁.lifted.size)).trans hd)
  let f := g ∘ tags F₁.basis.coarse
  refine ⟨n,hn,hb,B,E,hE,hμ,hF,hg,hc,scalar ∘ g,_,Fin.append (scalar ∘ V) U.B,
    (Corners.labels (f ∘ (toSteps p).symm)).trans ((Corners.alphabet f).trans hc'),
    Nat.add_le_add_right hv _,?_,?_,?_⟩
  · intro x hx
    have ht := (hh x hx).add (Corners.residual (g (tags F₁.basis.coarse x)))
    rw [sub_add_sub_cancel] at ht
    apply ht.mono
    rw [pow_succ (2:ℝ) (m₀+2)]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m₀+2)]
  · intro i x y q hq
    exact Corners.read_line (P:=V) hw (U.rank.trans hr) hd' (f ∘ point i x y) q
      (hl i x y q hq)
  exact Corners.exact_four (f:=f) (P:=V) hw (U.rank.trans hr) hd' hμ hl

#print axioms read_coarse
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
