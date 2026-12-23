import OrdersPackBundle
import OrdersChoiceAlphabet

/-! The coarse cutoff of the first chart costs at most a
linear number of bits in the next ordinary stack. Choose
the final scale after preparing that stack. -/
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
variable {Q}

def accepts (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (e m₀ w₀ q : ℕ) (L : ℕ → ℕ) :=
  10*2^w₀ ≤ 2^w ∧
  ∃ T : Joint.Chart.Data u (2^N) ((2^e)^7) Q.visible.X, ∃ M : Q.Tables e T,
  ∃ d : ℕ, ∃ X : ZMod p → Vec d, ∀ K' C' : ℕ,
    2 ≤ K' → K'^7 ≤ C' → 2^m₀ ≤ K' →
    ∃ F₀ : Fresh M X m₀ K' C',
      ∀ j ≥ 1, C'^9 ≤ 2^(j*t^b) →
      ∃ P₀ : Packet M (w₀+e) k,
        Packet.Bounds F₀ q (L j) (L j) P₀

def size₀ (r m q w e T j : ℕ) := 2+3*r+m+(q+w+e+2)+T+j

lemma scale₀ (r m q w e T j : ℕ) (ht : 1 ≤ t^b) :
    let a := size₀ r m q w e T j
    2 ≤ a ∧ 3*(r*t^(b+1)) ≤ a*t^(b+1) ∧
    m*t^b ≤ a*t^b ∧ q*t^b + (w*t^b+e*t^b) + 2 ≤ a*t^b ∧
    j*t^b ≤ a*t^b ∧ T*t^b ≤ a*t^b := by
  intro a
  have h (x : ℕ) (hx : x ≤ a) := Nat.mul_le_mul_right (t^b) hx
  have hr := Nat.mul_le_mul_right (t^(b+1)) (show 3*r ≤ a by unfold a size₀;omega)
  have hq := h (q+w+e+2) (by unfold a size₀;omega)
  rw [mul_assoc] at hr
  rw [add_mul,add_mul,add_mul] at hq
  exact ⟨by unfold a size₀;omega,hr,h m (by unfold a size₀;omega),by omega,
    h j (by unfold a size₀;omega),h T (by unfold a size₀;omega)⟩

def limit (D u e : ℕ) := D*(u+(u+63*e)+6*e)
lemma budget₀ (u e : ℕ) :
    u*t^b ≤ (u+63*e)*t^b ∧
    ((2^(e*t^b))^7)^9 ≤ (2:ℕ)^((u+63*e)*t^b) ∧
    u*t^b+(u+63*e)*t^b+6*(e*t^b) ≤ (u+(u+63*e)+6*e)*t^b := by
  simp only [add_mul,mul_assoc,← pow_mul]
  refine ⟨by omega,Nat.pow_le_pow_right (by decide) ?_,by omega⟩
  ring_nf
  omega

end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
