import OrdersWallEvaluate

/-! Within every specified matched pair the coarse row
cancels. The dual of the visible identity then kills the
entire fine row exactly. -/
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

variable {F₀} {q : Pairs p}

omit [Fact (Nat.Prime p)] in
lemma zero_of_pairs {V : Type} [AddCommGroup V] (q : Pairs p)
    (f : ZMod p → V) (h : ∀ i, f (q.plus i) = f (q.minus i)) :
    Slots q.ends q.weights f = 0 := by
  rw [q.evaluation,Pairs.value]
  exact sum_eq_zero fun i _ => by rw [h i,sub_self,smul_zero]

theorem zero_fine (h : Legal F₀ g' q) :
    Slots q.ends q.weights F₀.basis.fine = 0 := by
  have hh : Slots q.ends q.weights (fun t => F₀.basis.dual (X' t)) = 0 := by
    change eval (fun i => F₀.basis.dual.toAddMonoidHom ((X' ∘ q.ends) i)) q.weights = 0
    rw [Menu.eval_map,show eval (X' ∘ q.ends) q.weights = 0 from
      (q.evaluation _).trans h.zero,map_zero]
  have hc := zero_of_pairs q F₀.basis.coarse h.same
  funext i
  have h₁ := congrFun hh i
  have h₂ := congrFun hc i
  simp only [Slots,eval,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,Pi.zero_apply,
    F₀.basis.reads,smul_add,sum_add_distrib] at h₁ h₂ ⊢
  simp only [zsmul_eq_mul] at h₁ h₂ ⊢
  have he : ∑ j, (q.weights j : ℝ)*F₀.basis.coarse (q.ends j) i = 0 := by exact_mod_cast h₂
  rw [he,zero_add] at h₁
  exact_mod_cast h₁

theorem zero_row (h : Legal F₀ g' q) :
    Slots q.ends q.weights (fun t => Capacity.coordinate F₀.basis t True) = 0 := by
  have hc := zero_of_pairs q F₀.basis.coarse h.same
  have hf := zero_fine h
  have hz := Capacity.coordinate_sum F₀.basis q.ends (fun _ => True) q.weights
  unfold Slots at hc hf ⊢
  have H : Capacity.weights q.weights (fun _ => True) = q.weights := by
    funext i;simp [Capacity.weights]
  rw [H,q.mass,hf,hc] at hz
  refine hz.trans ?_
  unfold Capacity.pack
  funext i
  cases i using Fin.addCases with
  | left i => cases i using Fin.addCases <;> simp
  | right i => simp

#print axioms zero_fine
#print axioms zero_row
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
