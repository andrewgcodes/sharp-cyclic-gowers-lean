import OrdersDenomFrameDefs
import OrdersDenomFrameScale

/-! Rescale a rational basis by a single positive integer, preserving
its span while putting its entire exponential grid in the lattice. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset Cyclic.Sharp.Vertical
open Cyclic.Sharp (Z Torus Ext)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}

namespace Columns

theorem extend_scale (φ : VecQ r →ₗ[ℚ] VecQ d) (n : ℕ) (x : Vec r) :
    extendQ ((n:ℚ) • φ) x = (n:ℝ) • extendQ φ x := by
  have he : extendQ ((n:ℚ) • φ) = (n:ℝ) • extendQ φ := by
    apply of_rational_eq
    intro y
    rw [extendQ_apply,LinearMap.smul_apply,LinearMap.smul_apply,extendQ_apply]
    funext j
    simp [Cyclic.Sharp.Vertical.realQ]
  rw [he,LinearMap.smul_apply]

theorem scale (G : Model d) (φ : VecQ r →ₗ[ℚ] VecQ d)
    (hi : Function.Injective φ) (hr : φ.range = N) :
    ∃ (A : Columns G N r) (n : ℕ), 0 < n ∧ A.φ = (n:ℚ) • φ := by
  obtain ⟨n,hn,hg⟩ := G.exp_grid_map φ
  have hn' : (n:ℚ) ≠ 0 := by positivity
  have hinj : Function.Injective ⇑((n:ℚ) • φ) := fun _ _ he =>
    hi (smul_right_injective _ hn' he)
  have hrange : LinearMap.range ((n:ℚ) • φ) = N := by
    rw [← hr]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact φ.range.smul_mem _ (LinearMap.mem_range_self φ x)
    · rintro _ ⟨x,rfl⟩
      exact ⟨(n:ℚ)⁻¹ • x,by rw [LinearMap.smul_apply,map_smul,smul_inv_smul₀ hn']⟩
  refine ⟨⟨_,hinj,hrange,?_⟩,n,hn,rfl⟩
  intro x hx
  rw [extend_scale]
  exact hg n dvd_rfl x hx

end Columns

namespace Model
variable (G N)

theorem columns : Nonempty (Columns G N (finrank ℚ N)) := by
  let b := (Module.finBasis ℚ N).equivFun.symm
  let φ := N.subtype.comp b.toLinearMap
  have hi : Function.Injective φ := N.subtype_injective.comp b.injective
  have hr : φ.range = N := by
    unfold φ
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr b.surjective,Submodule.map_top,
      Submodule.range_subtype]
  obtain ⟨A,_,_,_⟩ := Columns.scale G φ hi hr
  exact ⟨A⟩

theorem frame (hN : G.Central N) : Nonempty (Frame G N (finrank ℚ N)) := by
  obtain ⟨A⟩ := G.columns N
  exact ⟨⟨A,hN⟩⟩

#print axioms columns
#print axioms frame
end Model
end Cyclic.Orders.Nil
end
