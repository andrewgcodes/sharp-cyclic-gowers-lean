import OrdersChartPrune

/-! From an actual anchored return to the slope law in a chosen
orientation. The domain may be any subset of the marked triples
on which the visible lifts are stable. No recurrence on the
raw pair projection is assumed. -/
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
theorem fitted (o : Fin 6)
    (V : ListData (fun e : Y.LetterAt (missing o) => e.value) H r)
    (c : (Fin Z.board.count → ℝ) →+ ℝ) (W : Submodule ℝ (Vec V.d))
    (hW : Gap (c ∘ V.U) W L)
    (T : Joint.Chart.Data u N C X) (hN : 2 ≤ N) (hC : N^7 ≤ C)
    (hd : 1000*d ≤ N) (hB : B+1 ≤ N) (hu : 2^u ≤ N)
    (hc : Y.CoversWord o B (Joint.Chart.scalar N) X)
    (hL : Gradient.Enough L ((B+1)^5) (2^(8*H))) (M : ℕ) [NeZero M]
    (P : ZMod p × ZMod p → ZMod p → Prop)
    (hs : ∀ i z, P i z → Y.markPoint o i z)
    (hst : ∀ i x, P i x → ∀ y, P i y → ∀ v, NearFour.Realizes X (x-y) v →
      ‖v‖ ≤ eps u → X x-X y = v)
    (hα : 0 ≤ α) (hp : α+2*Catalogue.rate B ≤ pr (fun z : Point (ZMod p) => P z.2 z.1)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ order B ∧
    ∃ f : ZMod p × ZMod p → Coeff d →+ Space (c ∘ V.U) W,
    ∃ a : ZMod p × ZMod p → Coeff d → Space (c ∘ V.U) W,
    ∃ S : Point (ZMod p) → Prop, (∀ z, S z → P z.2 z.1) ∧
      α^2-waste (Index B M) (1/(1+M*Catalogue.rate B)) (eps k) ≤ (order B:ℝ)*pr S ∧
      ∀ x i, S (x,i) → Close (step (c ∘ V.U) W)
        (Catalogue.radius (Fin d) B (Joint.Chart.scalar N) (2^(8*H)))
        (m • Y.imageRow o (Y.send o V c W) i x - (f i (T.fine x) + a i (T.coarse x))) := by
  let D₀ := fun i => 2*Catalogue.rate B ≤ pr (P i)
  let E₀ := fun z : Point (ZMod p) => D₀ z.2 ∧ P z.2 z.1
  have hE : α ≤ pr E₀ := (le_sub_iff_add_le.mpr hp).trans
    (Catalogue.prune P _ (by unfold Catalogue.rate;positivity))
  obtain ⟨hπ⟩ := Rectify.from_gap hW
  have h₀ : 1 ≤ Joint.Chart.scalar N := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  have ht := (Y.projected o V c W hc h₀ D₀).restrict hs
  obtain ⟨m,hm,hm',f,a,S,hS,hρ,hf⟩ := T.restrict hN hC hd hB hu Drift.roots
    (fun i _ => hst i) M (fun _ hi => hi) ht hπ hL
    (fun _ _ h => h) (eps_pos _).le hα hE
  exact ⟨m,hm,hm',f,a,S,fun z h => (hS z h).2,hρ,hf⟩

#print axioms fitted
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
