import OrdersChartFlexible

/-! Linear bit costs in every role. Once the ordinary chart and
the incoming density are fixed, the required historical horizons
are independent of the later cutoff and of the period gap. -/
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

set_option maxHeartbeats 1500000 in
theorem fitted_rate (o : Fin 6)
    (V : ListData (fun e : Y.LetterAt (missing o) => e.value) H r)
    (c : (Fin Z.board.count → ℝ) →+ ℝ) (W : Submodule ℝ (Vec V.d))
    (hW : Gap (c ∘ V.U) W L)
    (T : Joint.Chart.Data u (2^N) C X) (hC : (2^N)^7 ≤ C)
    (hx : Lifts u X) (hst : NearFour.StableGrid u X)
    (hcov : ∀ {B s : ℕ}, 10*((B+1)^5*s) ≤ 2^Z.board.b → ∀ j, Y.CoversWord j B s X)
    (hn : v+2*u+10 ≤ P) (hP : P ≤ N) (hw : 27*N+4 ≤ Z.board.b) (hk : 90*N ≤ k)
    (hL : 2^(3025*N+8*H+7) ≤ L)
    (E₀ : Point (ZMod p) → Prop) (hs : ∀ z, E₀ z → Y.markPoint o z.2 z.1)
    (hp : eps v ≤ pr E₀) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2^(12305*P) ∧
    ∃ f : ZMod p × ZMod p → Coeff d →+ Space (c ∘ V.U) W,
    ∃ a : ZMod p × ZMod p → Coeff d → Space (c ∘ V.U) W,
    ∃ S : Point (ZMod p) → Prop, (∀ z, S z → E₀ z) ∧
      eps (12307*P) ≤ pr S ∧
      ∀ x i, S (x,i) → Close (step (c ∘ V.U) W) (2^(12353*N+8*H+10))
        (m • Y.imageRow o (Y.send o V c W) i x - (f i (T.fine x) + a i (T.coarse x))) := by
  let _ := Catalogue.large_count P
  have hB := (Catalogue.width_succ P).le.trans (Nat.pow_le_pow_right (by decide) hP)
  have hL' : (2:ℝ)^(3025*P+8*H+7) ≤ L :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega : 3025*P+8*H+7 ≤ 3025*N+8*H+7)) hL
  have hd := Catalogue.large hx.size (show u+10 ≤ N by omega)
  have hN : 2 ≤ 2^N := Nat.le_self_pow (by omega) _
  have hc := hcov ((Catalogue.flexible_cost hP).trans
    (Nat.pow_le_pow_right (by decide) hw)) o
  obtain ⟨m,hm,hm',f,a,S,hS,hρ,hf⟩ := Y.fitted_any o V c W hW T hN hC hd
    hB (Nat.pow_le_pow_right (by decide) (by omega)) hc
    (Catalogue.need hL') (Catalogue.count P) hx hst E₀ hs
    (by unfold Catalogue.rate;positivity) (Catalogue.input_mass (n:=P) (u:=u) (by omega) hp)
  rw [Catalogue.linear] at hm'
  exact ⟨m,hm,hm',f,a,S,hS,Catalogue.retain (n:=P) (k:=k) (by omega) (by omega) hρ,
    fun x i h => (hf x i h).mono (Catalogue.flexible_radius hP (by omega))⟩

#print axioms fitted_rate
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
