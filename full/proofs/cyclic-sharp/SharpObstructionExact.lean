import SharpObstructionSegments
import SharpGowersClock
import SharpCoordJoint
import SharpControlSegmentDimension

/-! The exact threshold for nonperiodic integer curves in degree at
most three. The clock is used only to apply the cyclic equidistribution
theorem. Its auxiliary dimensions do not enter the obstruction. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance
open scoped Classical NNReal BigOperators ComplexConjugate
set_option autoImplicit false
variable {r d : ℕ} {δ : ℝ}

theorem exact_family (r : ℕ) (hr : 0 < r) :
    ∃ f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ,
      (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], (1/4:ℝ)^r ≤ Gowers.U 4 (f p)) ∧ Unrestricted (dim r) f := by
  obtain ⟨u,hu⟩ := joint_free_cycles (model r)
  have hs : ClockSmall u := by
    intro F hF e J he B hB ε hε
    exact clock_mixed_small hr hu hF J he B hB hε
  have h := unrestricted hs
  let f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ := fun p _ =>
    if Odd p then signal r (u p) else fun _ => 1
  refine ⟨f,?_,?_,?_⟩
  · intro p _ x
    unfold f
    split
    · exact signal_norm _ _
    · exact norm_one
  · intro p _
    unfold f
    split
    · next hodd => exact signal_lower hodd _
    · rw [Gowers.U_const,norm_one]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro M L ε he
    obtain ⟨P,hP⟩ := h M L ε he
    refine ⟨max P 3,?_⟩
    intro p _ hp ht
    have hodd := hp.odd_of_ne_two (by omega)
    simpa only [f,if_pos hodd] using hP p hp (le_of_max_le_left ht)

lemma exact_dimension (hr : 1 ≤ r) (hδ : (1/4:ℝ)^(r+1) ≤ δ)
    (hu : δ ≤ 1) (hd : dim r ≤ d) : Real.logb 2 (2/δ)^2 ≤ 8*d := by
  obtain ⟨hl,hb⟩ := segment_log hδ hu
  have he : (dim r:ℝ) ≤ d := by exact_mod_cast hd
  rw [dimension,Nat.cast_add,Nat.cast_choose_two] at he
  push_cast at he
  refine (pow_le_pow_left₀ hl hb 2).trans ?_
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith only [h,he]

#print axioms exact_family
#print axioms exact_dimension
end Cyclic.Sharp.Obstruction
end
