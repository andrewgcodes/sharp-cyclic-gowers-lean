import OrdersAlignLegal

/-! An actual recurrent letter in orientation 120 has two
integer hidden inputs. The third block is zero. -/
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
variable {F₀}
namespace Legal
variable {q : Pairs p} (h : Legal F₀ g' q)

include h
set_option maxHeartbeats 2500000 in
theorem real120 (a b : ZMod p)
    (hs : ∀ i, M.S (q.ends i,a,b))
    (h₁ : eps k ≤ pr (Star (M.S ∘ (Y.clocks.tasks 5).order) b (q.ends,q.weights)))
    (h₂ : eps k ≤ pr (Star (M.S ∘ (Y.clocks.tasks 3).order) a (q.ends,q.weights))) :
    ∃ z : Piece M (g'+e), z.sym.out = eval (fun i => F (q.ends i,a,b)) q.weights ∧
      z.sym.y 1 = a ∧ z.sym.y 2 = b ∧ z.z 0 = 0 ∧ (∀ i, z.full i) ∧
      (∀ i, (z.z 1 i:ℝ) = Slots q.ends q.weights (fun t => M.col.graph.E t b) i) ∧
      (∀ i, (z.z 2 i:ℝ) = Slots q.ends q.weights (fun t => M.last.graph.E t a) i) := by
  obtain ⟨s,hs',hy₁,hy₂,hn,hv₁,hv₂⟩ := Y.symbol120 a b (q.ends,q.weights)
    (h.valid 5).1 (fun i => M.sub _ (hs i)) (h.often _ _ h₁) (h.often _ _ h₂)
  have H (i) := M.support _ _ _ (hs i)
  obtain ⟨z₁,hb₁,he₁,hr₁⟩ := M.col.first q b F₀.all.col_left h.short
    (fun i => (H i).2.1) h.zero h.coarse
  obtain ⟨z₂,hb₂,he₂,hr₂⟩ := M.last.first q a F₀.all.last_left h.short
    (fun i => (H i).2.2) h.zero h.coarse
  let u : ∀ i, Coeff (Q.roleList i).d := entries (A:=fun i => Coeff (Q.roleList i).d) 0 z₁ z₂
  have hb : ∀ i k, (u i k).natAbs ≤ 2^(g'+e) := by
    intro i
    fin_cases i
    · intro k; change (0:ℤ).natAbs ≤ _;simp
    · exact hb₁
    · exact hb₂
  have hr : ∀ i, M.factor i • s.evalValue i = ev (Q.roleList i).U (u i) := by
    intro i
    fin_cases i
    · have hn' : s.evalValue 0 = 0 := by rw [Symbol.evalValue,hn];rfl
      change M.factor 0 • s.evalValue 0 = ev _ 0
      rw [hn',smul_zero]
      simp [ev]
    · change M.factor 1 • s.evalValue 1 = _
      rw [hv₁]
      exact hr₁
    · change M.factor 2 • s.evalValue 2 = _
      rw [hv₂]
      exact hr₂
  exact ⟨⟨s,u,fun _ => True,fun _ _ => trivial,hb,hr⟩,hs',hy₁,hy₂,rfl,fun _ => trivial,
    he₁,he₂⟩

#print axioms real120
end Legal
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
