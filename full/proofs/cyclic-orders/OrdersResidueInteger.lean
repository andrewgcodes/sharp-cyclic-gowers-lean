import OrdersResidueSecond

/-! The unpeeled input matrix has now been replaced by
the coarse-only matrix. Every line discrepancy belongs to
a bounded integral box without any choice of generators. -/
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
open Refine (Inside Chosen tags)
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)
open TripleSlope (entry companion)
open Alternating (zero_included weaken)
variable {i j : Fin 3} {y z : ZMod p} {q₀ : Point (ZMod p)}
variable {F₀}

set_option maxHeartbeats 2200000 in
theorem line_integer (i : Fin 3)
    (hy : Quad (M.S ∘ point j y z) q₀) (hz : alt4 X' q₀ = 0) :
    ∃ v : Coeff (Q.roleList i).d, (∀ k, (v k).natAbs ≤ 2^(2+e)) ∧
      ∃ a : ZMod p, alt4 (inputAt F₀ univ ∘ point j y z) q₀ i =
        matrix (Capacity.coordinate F₀.basis a False) (realZ v) := by
  rcases Refine.paths i j y z with he|⟨b₀,t,he⟩|⟨b₀,t,he⟩
  · subst j
    refine ⟨0,by simp,0,?_⟩
    have h : (fun x => inputAt F₀ univ (point i y z x) i) =
        rowMap (complement M i (y,z)) ∘ (fun t => Capacity.coordinate F₀.basis t False) := by
      funext x
      obtain ⟨hc,hx⟩ := TripleSlope.on_line i (y,z) x
      simp only [inputAt,mem_univ,not_true_eq_false,← comp_eval i (point i y z x),
        locate,hc,hx,Function.comp_apply]
      rfl
    rw [component]
    simp only [Function.comp_apply]
    erw [h,alt_map,alt_position F₀ hz,map_zero,map_zero]
    funext k
    simp [matrix]
    rfl
  · rw [he] at hy ⊢
    obtain ⟨v,hv,ht⟩ := left_integer (F₀:=F₀) i (y:=b₀)
      (weaken hy (fun s hs => ⟨t,hs⟩)) hz
    have h (s : ZMod p) : hidden M (point i s b₀ t) i = complement M i (s,b₀) := by
      rw [← comp_eval i (point i s b₀ t),(TripleSlope.on_line i (s,b₀) t).1]
    refine ⟨v,hv,t,?_⟩
    have hx (s) : location (point i s b₀ t) i = t :=
      (locate _ _).trans (TripleSlope.on_line i (s,b₀) t).2
    rw [held _ _ hx,ht]
    simp only [h,mem_univ,not_true_eq_false]
    rfl
  rw [he] at hy ⊢
  obtain ⟨v,hv,ht⟩ := right_integer (F₀:=F₀) i (y:=b₀)
    (weaken hy (fun s hs => ⟨t,hs⟩)) hz
  have h (s : ZMod p) : hidden M (point i b₀ s t) i = complement M i (b₀,s) := by
    rw [← comp_eval i (point i b₀ s t),(TripleSlope.on_line i (b₀,s) t).1]
  refine ⟨v,hv,t,?_⟩
  have hx (s) : location (point i b₀ s t) i = t :=
    (locate _ _).trans (TripleSlope.on_line i (b₀,s) t).2
  rw [held _ _ hx,ht]
  simp only [h,mem_univ,not_true_eq_false]
  rfl

#print axioms line_integer
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
