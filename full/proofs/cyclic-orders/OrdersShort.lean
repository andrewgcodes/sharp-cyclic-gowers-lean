import OrdersShortDecorrelation
import OrdersShortTail
import OrdersShortFourth

/-! Uniform scalar bounds for the simultaneous probes. The constants
precede the alphabet, the finite law, and the maps into the alphabet. -/
noncomputable section
namespace Cyclic.Orders
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {Ω H : Type} [Fintype Ω] [Fintype H] {m : ℕ} {α : ℝ}
    {ν : Law Ω} {X : Fin m → Ω → H}

theorem scalar_bounds (hm : 2 ≤ m) (c : Fin m → ℚ) (hc : ∀ i, c i ≠ 0)
    (ha : 1/2 < α) (hb : α < 1) :
    ∃ B b : ℕ, 1 ≤ B ∧ 1 ≤ b ∧ ∀ {Ω H : Type} [Fintype Ω] [Fintype H]
      (ν : Law Ω) (X : Fin m → Ω → H) (Z : Fin m → H → ℝ),
      Contract ν X α → (∑ i, ν.avg (fun ω => Z i (X i ω)^2)) ≤ (m:ℝ) →
      (∀ ω, 0 < ν.mass ω → ∑ i, (c i:ℝ)*Z i (X i ω) = 0) →
      ∀ i, (∀ t : ℝ, 0 ≤ t → ν.probability
        (fun ω => (B:ℝ)*(1+t)^b < |Z i (X i ω)|) ≤ Real.exp (-t)) ∧
        ν.avg (fun ω => Z i (X i ω)^4) ≤ (B:ℝ) := by
  obtain ⟨A,b,hA,hb',ht⟩ := Scalar.tails hm c hc ha hb
  obtain ⟨B,hB⟩ := exists_nat_gt (max (A:ℝ) ((A:ℝ)^4 + ∑' j, Scalar.cost A b j))
  have hAB := le_of_max_le_left hB.le
  refine ⟨B,b,hA.trans (Nat.cast_le.mp hAB),hb',?_⟩
  intro Ω H _ _ ν X Z h hsum hz i
  have hi := ht ν X Z h hsum hz
  refine ⟨?_,(Scalar.fourth_bound hA hb' ν (fun ω => Z i (X i ω))
    (fun t h₀ => hi t h₀ i)).trans (le_of_max_le_right hB.le)⟩
  intro t h₀
  refine le_trans ?_ (hi t h₀ i)
  exact ν.probability_mono fun _ hw =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hAB (by positivity : 0 ≤ (1+t)^b)) hw

#print axioms Contract.decorrelate
#print axioms scalar_bounds
end Cyclic.Orders
end
