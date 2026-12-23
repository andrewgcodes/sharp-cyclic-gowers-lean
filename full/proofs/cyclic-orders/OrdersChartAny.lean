import OrdersChartTransport

/-! Start from an arbitrary subset of the real marked triples.
The set used to certify supports may be strictly larger. -/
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
open Catalogue (rate order waste Index)
open NearFour.ShortGrid (Coeff)
open NearFour.Slope (Gap)
variable {r u C N : ℕ} {X : ZMod p → Vec d} {α L : ℝ}

set_option maxHeartbeats 1000000 in
theorem fitted_any (o : Fin 6)
    (V : ListData (fun e : Y.LetterAt (missing o) => e.value) H r)
    (c : (Fin Z.board.count → ℝ) →+ ℝ) (W : Submodule ℝ (Vec V.d))
    (hW : Gap (c ∘ V.U) W L)
    (T : Joint.Chart.Data u N C X) (hN : 2 ≤ N) (hC : N^7 ≤ C)
    (hd : 1000*d ≤ N) (hB : B+1 ≤ N) (hu : 2^u ≤ N)
    (hc : Y.CoversWord o B (Joint.Chart.scalar N) X)
    (hL : Gradient.Enough L ((B+1)^5) (2^(8*H))) (M : ℕ) [NeZero M]
    (hx : Lifts u X) (hst : NearFour.StableGrid u X)
    (E₀ : Point (ZMod p) → Prop) (hs : ∀ z, E₀ z → Y.markPoint o z.2 z.1)
    (hα : 0 ≤ α) (hp : α+2*Catalogue.rate B ≤ pr E₀ * eps u * eps u) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ order B ∧
    ∃ f : ZMod p × ZMod p → Coeff d →+ Space (c ∘ V.U) W,
    ∃ a : ZMod p × ZMod p → Coeff d → Space (c ∘ V.U) W,
    ∃ S : Point (ZMod p) → Prop, (∀ z, S z → E₀ z) ∧
      α^2-waste (Index B M) (1/(1+M*Catalogue.rate B)) (eps k) ≤ (order B:ℝ)*pr S ∧
      ∀ x i, S (x,i) → Close (step (c ∘ V.U) W)
        (Catalogue.radius (Fin d) B (Joint.Chart.scalar N) (2^(8*H)))
        (m • Y.imageRow o (Y.send o V c W) i x - (f i (T.fine x) + a i (T.coarse x))) := by
  obtain ⟨P,hP,hμ,hg⟩ := Joint.Chart.transport hx hst E₀
  obtain ⟨m,hm,hb,f,a,S,hS,hρ,hf⟩ := Y.fitted o V c W hW T hN hC hd hB hu hc hL M
    P (fun i z hi => hs _ (hP i z hi)) hg hα (hp.trans hμ)
  exact ⟨m,hm,hb,f,a,S,fun z hz => hP _ _ (hS z hz),hρ,hf⟩

#print axioms fitted_any
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
