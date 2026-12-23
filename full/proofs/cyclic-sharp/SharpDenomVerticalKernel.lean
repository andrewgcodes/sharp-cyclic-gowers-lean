import SharpDenomVerticalIdeal
import SharpNetworkSplitTorus

/-! Realize the connected kernel as the passive torus of an integral
splitting. This picks the connected image of the Lie kernel even if
the induced map between the tori has a larger kernel. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


variable (χ : Z (count G 3)) (U : Split (M G χ))

def inclusion : Vec (count G 1 - (M G χ).rank) →ₗ[ℝ] Horiz G :=
  U.realEquiv.symm.toLinearMap.comp (LinearMap.inr ℝ _ _)

theorem inclusion_apply (x : Vec (count G 1 - (M G χ).rank)) :
    inclusion G χ U x = U.realEquiv.symm (0,x) := rfl

theorem inclusion_inj : Function.Injective (inclusion G χ U) :=
  U.realEquiv.symm.injective.comp LinearMap.inr_injective

theorem kernel_dimension :
    Module.finrank ℝ (kernel G χ) = count G 1 - (M G χ).rank := by
  have h := (kernel G χ).finrank_quotient_add_finrank
  rw [kernel_codim] at h
  have hd : Module.finrank ℝ (Horiz G) = count G 1 := Module.finrank_fin_fun ℝ
  omega

theorem inclusion_range : (inclusion G χ U).range = kernel G χ := by
  have hs : (inclusion G χ U).range ≤ kernel G χ := by
    rintro _ ⟨x,rfl⟩
    rw [kernel_eq,LinearMap.mem_ker,Matrix.mulVecLin_apply,inclusion_apply]
    exact U.real_kernel x
  apply Submodule.eq_of_le_of_finrank_eq hs
  rw [LinearMap.finrank_range_of_inj (inclusion_inj G χ U),kernel_dimension]
  exact Module.finrank_fin_fun ℝ

def kernelTorus : Set (Torus (count G 1)) :=
  Ext.torus '' (kernel G χ : Set (Horiz G))

theorem kernel_torus_eq :
    kernelTorus G χ = Set.range (fun x => U.torusEquiv.symm (0,x)) := by
  rw [kernelTorus,← inclusion_range G χ U]
  ext t
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    refine ⟨Ext.torus x,?_⟩
    rw [inclusion_apply,← U.torus_real_symm,Ext.torus_zero]
  · rintro ⟨x,rfl⟩
    refine ⟨_,LinearMap.mem_range_self _ (Ext.rep x),?_⟩
    rw [inclusion_apply,← U.torus_real_symm,Ext.torus_zero,Ext.torus_rep]

theorem kernel_torus_connected : IsConnected (kernelTorus G χ) := by
  apply (kernel_connected G χ).image
  apply Continuous.continuousOn
  exact continuous_pi (fun j => (AddCircle.continuous_mk' 1).comp (continuous_apply j))

#print axioms inclusion_range
#print axioms kernel_torus_eq
#print axioms kernel_torus_connected
end Cyclic.Sharp.Vertical
end
