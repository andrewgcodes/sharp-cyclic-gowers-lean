import OrdersCrossingPublicRate
import OrdersJointDiagonal

/-! The common weight may vanish on part of the cyclic
block. Cancel it only where positive, and use the same
tolerance for every argument of the original table. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
variable {p r m J D n b : ℕ} {I : Type}
variable {P : X p (r+2) → I → ℂ} {s : History p} {g : X p (r+2) → ℂ}


variable [Fact (Nat.Prime p)]

def Controls (P : X p (r+2) → I → ℂ) (s : History p) (m J b : ℕ)
    (g : X p (r+2) → ℂ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → ∀ v w,
    pullCalls s m J (fun x y => ∀ i, ‖P x i - P y i‖ ≤ δ) v w →
    ‖g v-g w‖ ≤ (2:ℝ)^b * δ

lemma Controls.weighted (h : Controls P s m J b g)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) {v w : X p (r+2)}
    (he : pullCalls s m J (fun x y => ∀ i, a * ‖P x i - P y i‖ ≤ t) v w) :
    a * ‖g v-g w‖ ≤ (2:ℝ)^b * t := by
  rcases ha.eq_or_lt with hh|hh
  · rw [← hh,zero_mul]
    positivity
  have hn : pullCalls s m J (fun x y => ∀ i, ‖P x i - P y i‖ ≤ t/a) v w := by
    refine pull_mono s ?_ he
    intro x y hx i
    rw [le_div_iff₀ hh,mul_comm]
    exact hx i
  have hu := h (t/a) (div_nonneg ht ha) v w hn
  rw [mul_comm a,← le_div_iff₀ hh,mul_div_assoc]
  exact hu

#print axioms Controls.weighted

end Cyclic.Orders.Joint.Crossing
end
