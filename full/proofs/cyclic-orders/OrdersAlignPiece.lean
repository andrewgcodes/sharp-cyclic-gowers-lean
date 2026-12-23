import OrdersAlignDossier
import OrdersActivationScale
import OrdersCapacityClock

/-! One finite family may contain both genuine letters and
formal kernel terms. They use identical readout columns and
the original multipliers of the three tables. -/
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

variable (M) in
structure Piece (j : ℕ) where
  sym : Y.Symbol
  z : ∀ i, Coeff (Q.roleList i).d
  full : Fin 3 → Prop
  actual : ∀ i, sym.a i ≠ none → full i
  bounded : ∀ i k, (z i k).natAbs ≤ 2^j
  reads : ∀ i, M.factor i • sym.evalValue i = ev (Q.roleList i).U (z i)

variable (M) in
def formal (y : Fin 3 → ZMod p) (z : ∀ i, Coeff (Q.roleList i).d)
    (full : Fin 3 → Prop) (hb : ∀ i k, (z i k).natAbs ≤ 2^g')
    (hz : ∀ i, ev (Q.roleList i).U (z i) = 0) : Piece M g' where
  sym := Y.formal y
  z := z
  full := full
  actual := fun i h => (h rfl).elim
  bounded := hb
  reads i := by
    rw [hz]
    change M.factor i • (0 : Fin Z.board.count → ℝ) = 0
    exact smul_zero _

namespace Piece
variable (s : I → Piece M g')

def mixed (a : I) (i : Fin 3) :=
  outer (Capacity.coordinate F₀.basis ((s a).sym.y i) ((s a).full i)) ((s a).z i)

lemma charge_entries {D : ℕ} (hD : D ≤ 2^H) (z : Coeff D) (hz : ∀ i, (z i).natAbs ≤ 2^g')
    (c : ℕ) (hc : c ≤ 2^e) (he : e ≤ g') (hg : H+H+g'+1 ≤ A*t^b) :
    2^H*cost z + c ≤ 2^(A*t^b) := by
  have h : cost z ≤ D*2^g' := by
    apply (sum_le_sum (s:=univ) (fun i _ => hz i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have hm : 2^H*cost z ≤ 2^(H+H+g') := by
    apply (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ hD))).trans_eq
    rw [← mul_assoc,← pow_add,← pow_add]
  have hn := hc.trans (Nat.pow_le_pow_right (by decide) (by omega : e ≤ H+H+g'))
  apply (Nat.add_le_add hm hn).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hg

set_option maxHeartbeats 1400000 in
def present (hp : 2^e < p)
    (hd : r ≤ 2^H) (he : e ≤ g') (hg : H+H+g'+1 ≤ A*t^b)
    (i : Fin 3) : Symbol.Input (fun j => (s j).sym) i where
  width := r
  short := Q.roleList i
  z := fun j => (s j).z i
  mult := M.factor i
  pos := (M.factor_bounds i).1
  small := lt_of_le_of_lt (M.factor_bounds i).2 hp
  budget := fun j => charge_entries ((Q.roleList i).rank.trans hd) _
    ((s j).bounded i) _ (M.factor_bounds i).2 he hg
  input := fun j => (s j).reads i
  rows := 1+d+d
  coord := fun j => Capacity.coordinate F₀.basis ((s j).sym.y i) ((s j).full i)
  constant := Capacity.anchor d
  one := fun _ => Capacity.coordinate_anchor ..
  row := Capacity.clockRow F₀.basis (Board.label i Y.a)
  tick := by
    intro j hj
    rw [show (s j).full i = True from propext (iff_true_intro ((s j).actual i hj))]
    exact Capacity.tick F₀.basis F₀.move _ _

end Piece
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
