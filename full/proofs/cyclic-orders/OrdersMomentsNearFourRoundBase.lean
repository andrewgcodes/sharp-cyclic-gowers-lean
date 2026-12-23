import OrdersCoefficientsNearFourRoundDefs
import OrdersShortNearFour
import Mathlib.Algebra.Order.Round

/-! Retract onto the divisible image, then choose arbitrary preimages.
The additive identity is needed only modulo the period lattice. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace SnapGrid

variable {E G J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]

@[instance_reducible] def divisible_range (π : E →+ G) : DivisibleBy π.range ℤ := by
  apply divisibleByOfSMulRightSurj
  intro n hn y
  obtain ⟨x,rfl⟩ := π.rangeRestrict_surjective y
  refine ⟨π.rangeRestrict ((n:ℝ)⁻¹ • x),?_⟩
  change n • π.rangeRestrict ((n:ℝ)⁻¹ • x) = _
  rw [← map_zsmul,← Int.cast_smul_eq_zsmul ℝ,smul_inv_smul₀ (by exact_mod_cast hn)]

lemma preimages (π : E →+ G) :
    ∃ v : G → E, ∀ a b c d : G, ∀ z : E, π z = a-b-(c-d) →
      π (v a - v b - (v c - v d) - z) = 0 := by
  let h : DivisibleBy π.range ℤ := divisible_range π
  obtain ⟨f,hf⟩ := extend_of_kernel π π.rangeRestrict (fun x hx => Subtype.ext hx)
  choose v hv using fun g => π.rangeRestrict_surjective (f g)
  refine ⟨v,?_⟩
  intro a b c d z hz
  have he : π.rangeRestrict (v a - v b - (v c - v d) - z) = 0 := by
    simp only [map_sub,hv]
    rw [← map_sub,← map_sub,← map_sub,← hz,hf,sub_self]
  exact congrArg Subtype.val he

abbrev lattice (π : E →+ G) := π.toIntLinearMap.ker

lemma locally_finite [FiniteDimensional ℝ E] {π : E →+ G} (hπ : Far π 1) (R : ℝ) :
    {x : E | x ∈ lattice π ∧ ‖x‖ ≤ R}.Finite := by
  obtain ⟨U,_,hU,hu⟩ := (isCompact_closedBall (0:E) R).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/2)
  let s := fun y : E => {x : E | x ∈ lattice π ∧ dist x y < 1/2}
  have hs (y : E) : (s y).Subsingleton := by
    intro x hx z hz
    apply sub_eq_zero.mp
    apply hπ
    · exact (lattice π).sub_mem hx.1 hz.1
    · rw [← dist_eq_norm_sub]
      have he := dist_triangle x y z
      have hx' : dist x y < 1/2 := hx.2
      have hz' : dist z y < 1/2 := hz.2
      rw [dist_comm y z] at he
      linarith
  refine (hU.biUnion (fun y _ => (hs y).finite)).subset ?_
  rintro x ⟨hx,hR⟩
  have hb : x ∈ _root_.Metric.closedBall (0:E) R := by
    rwa [_root_.Metric.mem_closedBall,dist_zero_right]
  obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (hu hb)
  exact Set.mem_iUnion₂.mpr ⟨y,hy,hx,_root_.Metric.mem_ball.mp hd⟩

structure Grid (π : E →+ G) (J : Type) [Fintype J] (M : ℝ) where
  atom : J → E
  read : J → E →+ ℝ
  small : ∀ j, ‖atom j‖ ≤ 1
  bound : ∀ j x, |read j x| ≤ M * ‖x‖
  periodic : ∀ x, π x = 0 → ∀ j, ∃ z : ℤ, read j x = (z:ℝ)
  synth : ∀ x, (∑ j, read j x • atom j) = x

#print axioms preimages
#print axioms locally_finite
end SnapGrid
end Cyclic.Orders.NearFour.Metric
end
