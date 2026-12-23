import OrdersMetricWordSurface

/-! Bound the rectangle event and the three unary
alphabets before the word length is chosen. The resulting
axis budget is independent of that length. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open ScaledPair (Selection Second Source SecondBound Working)
open Response (Point)
open Response.Refine (Chosen)
variable {J K D O q a c B v h h' : ℕ}


def sampleCost (b C : ℕ) :=
  C + ScaledPair.eventCost (1+8*b) 1 C + ScaledPair.tagCost (1+8*b) 1 C C

theorem axes_price (b C : ℕ) (hC : 1 ≤ C) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {G Z : Type} [AddCommGroup G]
      [AddCommGroup Z] [Module ℝ Z] {m r l L K t B : ℕ}
      {π : Vec r →+ G} {cover : Z →+ G} {F : ZMod p → ZMod p → G} {Q : ScaledPair.Pair p → Prop}
      (X : Source π cover F Q n m n L C K t)
      (T : SecondBound X b l B),
      ∃ U : AxisFamily (D*n) X.P.Y, eps (D*n) ≤ pr (Working T U) := by
  let A := sampleCost b C
  have ha : 1 ≤ A := by unfold A sampleCost;omega
  obtain ⟨D,hD,h⟩ := ScaledPair.prepare A ha
  refine ⟨D,ha.trans hD,?_⟩
  intro n hn p _ G Z _ _ _ m r l L K t B π cover F Q X T
  refine h n hn T ?_ ?_ ?_
  · exact (ScaledPair.tag_price _ X.jle X.hle').trans
      (Nat.mul_le_mul_right n (by unfold A sampleCost;omega))
  · exact (ScaledPair.event_price _ X.hle).trans
      (Nat.mul_le_mul_right n (by unfold A sampleCost;omega))
  exact X.cle.trans (Nat.mul_le_mul_right n (by unfold A sampleCost;omega))

#print axioms axes_price

end Cyclic.Orders.Joint.MetricWord
end
