import OrdersTestDifference

/-! Intersect the large padding subsets for all chosen
characters and the final comparison character. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open Cube (pr)
variable [Nonempty W] [NeZero n]

theorem kept (P : Fin n → W → Prop) (Q : W → Prop)
    (hp : ∀ i, 4*(n:ℝ)*pr (P i) ≤ 1)
    (hq : 4*(n:ℝ)*pr Q ≤ 1) :
    ∃ S : Finset W, Fintype.card W ≤ 2*S.card ∧
      ∀ i w, w ∈ S → ¬P i w ∧ ¬Q w := by
  have hn := (show (1:ℝ) ≤ n by exact_mod_cast (NeZero.pos n))
  have h₁ : pr (fun w => ∃ i, P i w) ≤ 1/4 := by
    have hh (i) : pr (P i) ≤ 1/(4*(n:ℝ)) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact hp i
    apply (Cube.pr_union_bound hh).trans
    rw [Counting.size,Fintype.card_fin]
    exact le_of_eq (by field_simp)
  have h₂ : pr Q ≤ 1/4 := by
    nlinarith only [hq,mul_le_mul_of_nonneg_right hn (Cube.pr_range Q).1]
  let E := fun w => (∃ i, P i w) ∨ Q w
  have hu : pr E ≤ 1/4 + 1/4 := (Cube.union_bound _ _).trans (add_le_add h₁ h₂)
  let S := @Finset.filter W (fun w => ¬E w) (fun w => Classical.propDecidable (¬E w)) univ
  have hs : 1/2 ≤ pr (fun w => ¬E w) := by rw [Cube.pr_not];linarith only [hu]
  refine ⟨S,?_,fun i w hw => ?_⟩
  · rw [Cube.pr_num,Counting.size,le_div_iff₀ (by positivity),one_div,inv_mul_eq_div,
      div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ)] at hs
    change (Fintype.card W:ℝ) ≤ 2*S.card at hs
    exact_mod_cast hs
  have h := (@Finset.mem_filter W (fun w => ¬E w) (fun w => Classical.propDecidable (¬E w)) univ w).mp hw |>.2
  exact ⟨fun hi => h (.inl ⟨i,hi⟩),fun hi => h (.inr hi)⟩

#print axioms kept
end Cyclic.Orders.Joint.Test
end
