import OrdersEdgeLaw

/-! Fit a single axis of the projected expression. The
subdomain can carry additional restrictions made in earlier
directions. -/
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
open NearFour.Anchor (realZ)
open NearFour.Slope (Rep read)
open Joint.Drift (project)
variable {δ : Fin 3 → ℕ} {a R₀ : ℕ}
variable {F₀} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))
open Catalogue (Tested width rate count)

open Catalogue (order waste Index)
variable {α : ℝ} {D' n₀ k₀ : ℕ}

set_option maxHeartbeats 3000000 in
theorem slope (hc : Complete F₀ g' P₀) (i : Fin 3)
    (hr : 10*2^g' ≤ 2^Z.board.b) (hK : 2 ≤ K') (hC : K'^7 ≤ C')
    (hd : 1000*d ≤ K') (hB : B+1 ≤ K') (hu : 2^m' ≤ K')
    (he : 10*((B+1)^5*Joint.Chart.scalar K') ≤ 2^g')
    (hR : 24*a+6 ≤ 8*n₀) (hτ : 2*eps k ≤ eps k₀)
    (hW : Gap U.B W L) (hL : Gradient.Enough L ((B+1)^5) (2^(8*n₀)))
    (J' : ℕ) [NeZero J'] (E₀ : Point (ZMod p) → Prop)
    (hs : ∀ z, E₀ z → sectionAt M i z.2 z.1)
    (hα : 0 ≤ α) (hp : α+2*Catalogue.rate B ≤ pr E₀ * eps m' * eps m') :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ order B ∧
    ∃ f : ZMod p × ZMod p → Coeff d →+ Space U.B W,
    ∃ g : ZMod p × ZMod p → Coeff d → Space U.B W,
    ∃ S : Point (ZMod p) → Prop, (∀ z, S z → E₀ z) ∧
      α^2-waste (Index B J') (1/(1+J'*Catalogue.rate B)) (eps k₀) ≤ (order B:ℝ)*pr S ∧
      ∀ x y, S (x,y) → Close (step U.B W)
        (Catalogue.radius (Fin d) B (Joint.Chart.scalar K') (2^(8*n₀)))
        (m • evaluation U W i y x - (f y (F₀.basis.fine x) + g y (F₀.basis.coarse x))) := by
  obtain ⟨P',hP,hμ,hst⟩ := Joint.Chart.transport F₀.lifted F₀.stable E₀
  let D₀ := fun y => 2*Catalogue.rate B ≤ pr (P' y)
  let E₁ := fun z : Point (ZMod p) => D₀ z.2 ∧ P' z.2 z.1
  have hE : α ≤ pr E₁ := (le_sub_iff_add_le.mpr (hp.trans hμ)).trans
    (Catalogue.prune P' _ (by unfold Catalogue.rate;positivity))
  obtain ⟨hπ⟩ := Rectify.from_gap hW
  have h₀ : 1 ≤ Joint.Chart.scalar K' := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  have ht := law U W hc i hr h₀ he D₀ P' (fun y x hy => hs _ (hP y x hy))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hR) hτ
  obtain ⟨m,hm,hm',f,g,S,hS,hρ,hf⟩ := F₀.basis.restrict_matched hK hC hd hB hu Drift.roots
    (fun y _ => hst y) J' (fun _ hi => hi) ht hπ hL
    (fun _ _ h => h) (eps_pos _).le hα hE
  exact ⟨m,hm,hm',f,g,S,fun z h => hP _ _ (hS z h).2,hρ,hf⟩

#print axioms slope
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
