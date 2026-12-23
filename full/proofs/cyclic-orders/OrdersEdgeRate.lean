import OrdersEdgeRestriction

/-! Bound the multiplier and density using only the input
mass and the size of the ordinary stack. A larger final cutoff
affects only the error and the required gap. -/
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
variable {T₀ e₀ a₀ : ℕ} {F₁ : Fresh M X' m' (2^T₀) C'} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₁ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))
open Catalogue (Tested width rate count)

lemma exceptions (h : 90*a₀+1 ≤ k) : 2*eps k ≤ eps (90*a₀) := by
  apply (mul_le_mul_of_nonneg_left (eps_le h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [eps,pow_succ,eps]
  field_simp

set_option maxHeartbeats 4200000 in
theorem slope_rate (hc : Complete F₁ g' P₀) (i : Fin 3)
    (hr : 10*2^g' ≤ 2^Z.board.b) (hC : (2^T₀)^7 ≤ C')
    (hn : e₀+2*m'+10 ≤ a₀) (hP : a₀ ≤ T₀) (hw : 27*T₀+4 ≤ g') (hk : 90*T₀+1 ≤ k)
    (hW : Gap U.B W L) (hL : 2^(3025*T₀+8*(3*a+1)+7) ≤ L)
    (E₀ : Point (ZMod p) → Prop) (hs : ∀ z, E₀ z → sectionAt M i z.2 z.1)
    (hp : eps e₀ ≤ pr E₀) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2^(12305*a₀) ∧
    ∃ f : ZMod p × ZMod p → Coeff d →+ Space U.B W,
    ∃ g : ZMod p × ZMod p → Coeff d → Space U.B W,
    ∃ S : Point (ZMod p) → Prop, (∀ z, S z → E₀ z) ∧ eps (12307*a₀) ≤ pr S ∧
      ∀ x y, S (x,y) → Close (step U.B W) (2^(12353*T₀+8*(3*a+1)+10))
        (m • evaluation U W i y x - (f y (F₁.basis.fine x) + g y (F₁.basis.coarse x))) := by
  let _ := Catalogue.large_count a₀
  have hB := (Catalogue.width_succ a₀).le.trans (Nat.pow_le_pow_right (by decide) hP)
  have hL' : (2:ℝ)^(3025*a₀+8*(3*a+1)+7) ≤ L :=
    le_trans (pow_le_pow_right₀ (by norm_num)
      (by omega : 3025*a₀+8*(3*a+1)+7 ≤ 3025*T₀+8*(3*a+1)+7)) hL
  have hd := Catalogue.large F₁.lifted.size (show m'+10 ≤ T₀ by omega)
  have hN : 2 ≤ 2^T₀ := Nat.le_self_pow (by omega) _
  have h₀ := (Catalogue.flexible_cost hP).trans (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨m,hm,hm',f,g,S,hS,hρ,hf⟩ := slope U W hc i hr hN hC hd hB
    (Nat.pow_le_pow_right (by decide) (by omega)) h₀ (by omega : 24*a+6 ≤ 8*(3*a+1))
    (exceptions hk) hW (Catalogue.need hL') (Catalogue.count a₀) E₀ hs
    (by unfold Catalogue.rate;positivity) (Catalogue.input_mass (n:=a₀) (u:=m') (by omega) hp)
  rw [Catalogue.linear] at hm'
  exact ⟨m,hm,hm',f,g,S,hS,Catalogue.retain (n:=a₀) (k:=90*T₀) (by omega) (by omega) hρ,
    fun x y h => (hf x y h).mono (Catalogue.flexible_radius hP (by omega))⟩

#print axioms slope_rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
