import OrdersPlaneSeparate
import OrdersDecodeReturn
import OrdersPlaneComparison

/-! The full vector identity for one chosen table, under
explicit bounds on the lifting calls and gap. All terms are
computed on the original scalar table, including the factor
from clearing its individual letter denominators. -/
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
variable {Y} (Q : Y.Plan u v P N r L)
open Joint.Scale (paired density pairCost pairError)
variable {b₁ b₂ h z B₀ : ℕ}

def cost₁ (N u s : ℕ) := paired (12307*N) u s

set_option maxHeartbeats 4000000 in
theorem identity (o : Fin 6) (S : Point (ZMod p) → Prop)
    (hS : ∀ z, S z → Y.domain o z) (hρ : eps v ≤ pr S)
    (hs : 2*(12307*N+4*u)+3 ≤ s)
    (hl : 2^(2000000*s+error P N H+100) ≤ L)
    (hC : (2^N)^7 ≤ C) (hs' : (Joint.Chart.Data.laterBase s)^7 ≤ C)
    (T : Joint.Chart.Data u (2^N) C Q.visible.X)
    (hb : Joint.Scale.Budget p Q.visible.dim (Q.coefficients o).list.d u C
      (error P N H) (cost₁ N u s) (94*s) (pairCost s) (pairError s (error P N H))
      b₁ b₂ h z L)
    (hR : 2^z + (Q.coefficients o).list.d*L + 1 ≤ 2^B₀)
    (h₁ : b₁+u ≤ B₀) (h₂ : b₂+u ≤ B₀) :
    let V := (Q.coefficients o).list
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ q₀ ≤ 2^(h+(12305*P+12305*N)+2*H) ∧
    ∃ E₁ : ZMod p × ZMod p → Prop,
      (∀ x y, E₁ (x,y) → Joint.Plane.has S (v+1) x y) ∧
        eps (Joint.Scale.density (cost₁ N u s) b₁ b₂) ≤ pr E₁ ∧
      ∃ (r' s' : ℕ) (g : Coeff Q.visible.dim → Coeff Q.visible.dim → Fin Z.board.count → ℝ),
      ∃ M : Menu.Plane p r' s' V.d B₀ E₁
        (fun a b => q₀ • (Y.clocks.tasks o).q a b - g (T.coarse a) (T.coarse b)),
        M.U = V.U := by
  intro V
  obtain ⟨q,hq,hq',T',_,ht,he⟩ := Q.compare o S hS hρ hs hl hC hs' T
  let W := Q.W o
  let A := (Q.coefficients o).enc
  let E₀ := fun z : ZMod p × ZMod p => Joint.Plane.has S (v+1) z.1 z.2
  have eq : (fun x y => q • (Q.coefficients o).measured W x y) =
      Decode.measured A W (q*V.D) := by
    funext x y
    change q • real A.coeff W (V.D • A.scalar x y) =
      real A.coeff W ((q*V.D) • A.scalar x y)
    simp only [mul_smul,map_nsmul]
  have hf : Separate E₀ (Decode.measured A W (q*V.D)) := by
    rw [← eq]
    exact Y.restrict_table o ((real (Q.coefficients o).U W).comp (V.D • A.encode))
      S hS _ q
  change Joint.Chart.Data.Compared _ _ _ _ (fun x y => q • (Q.coefficients o).measured W x y)
    Q.visible.X T' E₀ at he
  rw [eq] at he
  obtain ⟨l,hl₁,hl₂,E₁,he₁,he₂,r',s',g,M,hM⟩ :=
    Decode.decode A T' hb Q.visible.lifts Q.visible.stable hf (Q.gap o) hR he h₁ h₂ le_rfl
  refine ⟨l*(q*V.D),Nat.mul_pos hl₁ (Nat.mul_pos hq V.pos),?_,
    E₁,fun _ _ he => he₁ _ he,he₂,r',s',g,?_⟩
  · apply (Nat.mul_le_mul hl₂ (Nat.mul_le_mul hq' V.bound)).trans
    rw [← mul_assoc,← pow_add,← pow_add]
  rw [← ht]
  exact ⟨M,hM⟩

#print axioms identity
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
