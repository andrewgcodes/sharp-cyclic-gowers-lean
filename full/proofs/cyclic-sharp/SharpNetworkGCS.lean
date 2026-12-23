import SharpNetworkGCSReflect

/-! # Mixed twisted Gowers–Cauchy–Schwarz

A family of bounded measurable sections may have different automorphy
constants, as long as those constants vary multiplicatively affinely on
the cube and all sections have the same base-dependent twist. -/

noncomputable section
namespace Cyclic.Sharp.Twist
open MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate Pointwise Matrix
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}

variable {F : Family d} {θ : Phases d}

theorem Mixed.iterate (h : Mixed B θ F) (s : Corner) :
    ‖mixedMean F‖ ^ (2^s.card) ≤
      ∏ v ∈ s.powerset, ‖mixedMean (Gowers.restrictFaces s v F)‖ := by
  induction s using Finset.induction_on generalizing F θ with
  | empty =>
    have he : Gowers.restrictFaces ∅ ∅ F = F := by funext w; simp [Gowers.restrictFaces]
    simp [he]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',pow_mul,prod_powerset_insert hi]
    apply le_trans (pow_le_pow_left₀ (sq_nonneg _) (Reflection.reflect h i) _)
    rw [mul_pow]
    apply mul_le_mul _ _ (by positivity) (prod_nonneg fun _ _ => norm_nonneg _)
    · apply (ih (h.erase i)).trans_eq
      refine prod_congr rfl fun v hv => ?_
      have hvi : i ∉ v := fun h => hi (mem_powerset.mp hv h)
      have he : Gowers.restrictFaces s v (fun w => F (w.erase i)) =
          Gowers.restrictFaces (Insert.insert i s) v F := by
        funext w
        apply congrArg F
        ext j
        by_cases hj : j = i
        · simp [hj,hvi]
        · simp [hj]
      rw [he]
    · apply (ih (h.insert i)).trans_eq
      refine prod_congr rfl fun v _ => ?_
      have he : Gowers.restrictFaces s v (fun w => F (Insert.insert i w)) =
          Gowers.restrictFaces (Insert.insert i s) (Insert.insert i v) F := by
        funext w
        apply congrArg F
        ext j
        by_cases hj : j = i <;> simp [hj]
      rw [he]

theorem Mixed.pow_bound (h : Mixed B θ F) :
    ‖mixedMean F‖^8 ≤ ∏ w, ‖cubeMean (F w)‖ := by
  have he (v : Corner) : Gowers.restrictFaces univ v F = fun _ => F v := by
    funext w
    unfold Gowers.restrictFaces
    apply congrArg F
    ext j
    simp
  have hi := h.iterate univ
  rw [powerset_univ,card_univ,Fintype.card_fin] at hi
  simp only [he] at hi
  exact hi

theorem Mixed.bound (h : Mixed B θ F) :
    ‖mixedMean F‖ ≤ ∏ w, ‖cubeMean (F w)‖ ^ ((8:ℝ)⁻¹) := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (prod_nonneg (fun _ _ => by positivity))
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [← prod_pow]
  apply h.pow_bound.trans_eq
  refine prod_congr rfl fun w _ => ?_
  rw [← Real.rpow_mul_natCast (norm_nonneg _)]
  norm_num

theorem mixed_CS_pow (h : ∀ w, Conditions M B (θ w) (F w)) (ha : Affine θ) :
    ‖mixedMean F‖^8 ≤ ∏ w, ‖cubeMean (F w)‖ :=
  (of_conditions h ha).pow_bound

theorem mixed_CS (h : ∀ w, Conditions M B (θ w) (F w)) (ha : Affine θ) :
    ‖mixedMean F‖ ≤ ∏ w, ‖cubeMean (F w)‖ ^ ((8:ℝ)⁻¹) :=
  (of_conditions h ha).bound

#print axioms Mixed.pow_bound
#print axioms mixed_CS_pow
#print axioms mixed_CS

end Cyclic.Sharp.Twist
end
