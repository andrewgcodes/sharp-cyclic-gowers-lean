import OrdersOrderedBasic
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! The joint regularity conditions used at the bottom are equivalent
to an exact bilinear model with finite input dimensions. -/
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

variable [AddCommGroup V] [Module ℚ V]

theorem coordinate_map {I : Type} [Fintype I] (X : I → V) :
    ∃ c : V →ₗ[ℚ] (I → ℚ), ∀ i, (∑ j, c (X i) j • X j) = X i := by
  let f := Fintype.linearCombination ℚ X
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := s.exists_extend
  refine ⟨g,fun i => ?_⟩
  let w : I → ℚ := Pi.single i 1
  have he : f w = X i := by simp [f,w,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  have he' : g (f w) = s (f.rangeRestrict w) := LinearMap.congr_fun hg (f.rangeRestrict w)
  have h : f (g (f w)) = f w := by
    rw [he']
    exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict w))
  rw [he] at h
  exact h

variable [AddCommGroup H] [AddCommGroup U] [Module ℚ U]
  [AddCommGroup W] [Module ℚ W]

theorem Bottom.of_product {Y : H → U} {Z : Row r H W} (hY : Regular l Y)
    (hZ : A r l Z) (M : U →ₗ[ℚ] W →ₗ[ℚ] V) :
    Bottom r l (fun x z => M (Y x) (Z z)) :=
  ⟨hY.map (LinearMap.pi (fun z => M.flip (Z z))),
    hZ.map (LinearMap.pi (fun x => M (Y x)))⟩

theorem bottom_iff_product [Fintype H] {F : H → Row r H V} :
    Bottom r l F ↔ ∃ (Y : H → H → ℚ) (Z : Row r H (Row r H ℚ))
      (M : (H → ℚ) →ₗ[ℚ] (Row r H ℚ) →ₗ[ℚ] V),
        Regular l Y ∧ A r l Z ∧ ∀ x z, F x z = M (Y x) (Z z) := by
  constructor
  · intro h
    let T := fun (z : Fin r → H) x => F x z
    obtain ⟨c,hc⟩ := coordinate_map F
    obtain ⟨d,hd⟩ := coordinate_map T
    let L := Fintype.linearCombination ℚ T
    let M : (H → ℚ) →ₗ[ℚ] (Row r H ℚ) →ₗ[ℚ] V :=
      ∑ i : H, (LinearMap.proj i).smulRight ((LinearMap.proj i).comp L)
    refine ⟨_,_,M,h.1.map c,h.2.map d,?_⟩
    intro x z
    have hh : L (d (T z)) = T z := hd z
    change F x z = M (c (F x)) (d (T z))
    simp only [M,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,hh]
    simpa only [Finset.sum_apply,Pi.smul_apply,T] using (congrFun (hc x) z).symm
  · rintro ⟨Y,Z,M,hy,hz,he⟩
    rw [show F = fun x z => M (Y x) (Z z) from funext fun x => funext (he x)]
    exact Bottom.of_product hy hz M

end Cyclic.Orders.Ordered
end
