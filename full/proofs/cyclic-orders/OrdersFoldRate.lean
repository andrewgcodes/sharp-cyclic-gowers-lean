import OrdersFoldRead

/-! Two powers are used for the lattice distortion. The
remaining logarithm in the growth estimate is recovered by
counting digits on the same scale as the initial signal. -/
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

open Filter

structure Admissible (a r L R₀ ℓ : ℕ) : Prop where
  pos : 2 ≤ a
  bits : ℓ ≤ a
  loss : Gate.loss ℓ ≤ 8*a
  labels : L+2 ≤ 2^ℓ
  rank : R₀ ≤ 2^ℓ
  total : L ≤ a*R₀
  padding : 18*r ≤ 2^a

theorem admissible (b R₁ D₀ : ℕ) (hb : 2 ≤ b) :
    ∃ n : ℕ, ∀ t ≥ n, Admissible (t^b) (R₁*t^(b+1)) (D₀*t^(3*b+2))
      (D₀*t^(2*b+2)) t := by
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop (8:ℕ),
    NearFour.Extract.eventually_small (18*R₁) (b+1),
    NearFour.Extract.eventually_small (D₀+2) (3*b+2),
    NearFour.Extract.eventually_small D₀ (2*b+2)] with t ht hr hj hd
  have hp := Nat.le_self_pow (show b ≠ 0 by omega) t
  have hl := Nat.pow_le_pow_right (by omega : 0 < t) hb
  have hh : 1 ≤ t^(3*b+2) := Nat.one_le_pow _ _ (by omega)
  rw [mul_assoc] at hr
  rw [add_mul] at hj
  refine ⟨by omega,hp,?_,by omega,hd,?_,hr.trans (Nat.pow_le_pow_right (by decide) hp)⟩
  · unfold Gate.loss
    nlinarith
  rw [show 3*b+2=b+(2*b+2) by omega,pow_add]
  exact le_of_eq (by ring)

#print axioms admissible
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
