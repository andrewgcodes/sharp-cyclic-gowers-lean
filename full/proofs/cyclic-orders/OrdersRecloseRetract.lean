import OrdersRecloseTransfer

/-! An integral retraction with no norm charge.
It will only enter the unrestricted coefficients. Since the
image in the real quotient has no integer torsion, the map
on the grid splits over the integers. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k A t : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (M : ℝ)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj scalar_extension)


structure Retraction (W : Submodule ℝ (Vec d)) where
  P : Vec d →ₗ[ℝ] Vec d
  image : ∀ x, integral x → integral (P x) ∧ P x ∈ W
  fixes : ∀ x, integral x → x ∈ W → P x = x

theorem retract (W : Submodule ℝ (Vec d)) : Nonempty (Retraction W) := by
  obtain ⟨j,hj⟩ := W.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  let F := ((j.comp W.mkQ).restrictScalars ℤ).comp (cast d)
  have hF (z) : F z = 0 ↔ cast d z ∈ W := by
    change j (W.mkQ (cast d z)) = 0 ↔ _
    constructor
    · intro hz
      have hk := LinearMap.congr_fun hj (W.mkQ (cast d z))
      rw [LinearMap.comp_apply,hz,map_zero,LinearMap.id_apply] at hk
      exact (Submodule.Quotient.mk_eq_zero W).mp hk.symm
    intro hz
    have hk : W.mkQ (cast d z) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hz
    rw [hk,map_zero]
  obtain ⟨s,hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let P := (LinearMap.id : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) - s.comp F.rangeRestrict
  have hP (z) : cast d (P z) ∈ W := by
    apply (hF _).mp
    change F (z - s (F.rangeRestrict z)) = 0
    have hh : F (s (F.rangeRestrict z)) = F z :=
      congrArg Subtype.val (LinearMap.congr_fun hs (F.rangeRestrict z))
    rw [map_sub,hh,sub_self]
  let T := (cast d).comp P
  choose g hg using fun i : Fin d => scalar_extension
    ((LinearMap.proj i : Vec d →ₗ[ℤ] ℝ).comp T)
  let R := LinearMap.pi g
  have he (z : Fin d → ℤ) : R (cast d z) = cast d (P z) := funext fun i => hg i z
  refine ⟨⟨R,?_,?_⟩⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := cast_surj hx
    rw [he]
    exact ⟨cast_integral _,hP z⟩
  intro x hx hw
  obtain ⟨z,rfl⟩ := cast_surj hx
  have hz : F.rangeRestrict z = 0 := Subtype.ext ((hF _).mpr hw)
  rw [he]
  simp [P,hz]

#print axioms retract

end Cyclic.Orders.Joint.Reclose
end
