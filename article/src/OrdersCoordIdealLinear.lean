import OrdersCoordIdealNormal

/-! Extension of scalars for the rational subspaces used in factors.
The dimensions, intersections, images and inverse images agree with
the corresponding operations in the real logarithmic coordinates. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Cyclic.Sharp.Vertical Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e m : ℕ}

theorem realSpace_bot (d : ℕ) : realSpace (⊥ : Submodule ℚ (VecQ d)) = ⊥ := by
  apply bot_unique
  apply realSpace_le
  intro x hx
  change x = 0 at hx
  rw [hx,realQ_zero]
  exact Submodule.zero_mem _

theorem realSpace_sup (U V : Submodule ℚ (VecQ d)) :
    realSpace (U ⊔ V) = realSpace U ⊔ realSpace V := by
  refine le_antisymm (realSpace_le ?_)
    (sup_le (realSpace_mono le_sup_left) (realSpace_mono le_sup_right))
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨realQ y,realSpace_mem hy,realQ z,realSpace_mem hz,by
    funext i
    simp [Cyclic.Sharp.Vertical.realQ]⟩

theorem realSpace_inf (U V : Submodule ℚ (VecQ d)) :
    realSpace (U ⊓ V) = realSpace U ⊓ realSpace V := by
  apply Submodule.eq_of_le_of_finrank_eq (le_inf (realSpace_mono inf_le_left)
    (realSpace_mono inf_le_right))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (realSpace U) (realSpace V)
  rw [← realSpace_sup,realSpace_finrank,realSpace_finrank,realSpace_finrank] at h
  rw [realSpace_finrank]
  exact Nat.add_left_cancel ((Submodule.finrank_sup_add_finrank_inf_eq U V).trans h.symm)

theorem realSpace_codim (U : Submodule ℚ (VecQ d)) :
    finrank ℝ (Vec d ⧸ realSpace U) = finrank ℚ (VecQ d ⧸ U) := by
  have h := (realSpace U).finrank_quotient_add_finrank
  rw [realSpace_finrank,finrank_fin_fun] at h
  have h' := U.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at h'
  exact Nat.add_right_cancel (h.trans h'.symm)

theorem realSpace_ker (f : VecQ d →ₗ[ℚ] VecQ e) :
    realSpace f.ker = (extendQ f).ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply realSpace_le
    intro x hx
    rw [LinearMap.mem_ker,extendQ_apply,LinearMap.mem_ker.mp hx,realQ_zero]
  rw [realSpace_finrank]
  have h := (extendQ f).finrank_range_add_finrank_ker
  rw [extendQ_range,realSpace_finrank,finrank_fin_fun] at h
  have h' := f.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at h'
  exact Nat.add_left_cancel (h'.trans h.symm)

lemma extendQ_compose (g : VecQ e →ₗ[ℚ] VecQ m) (f : VecQ d →ₗ[ℚ] VecQ e) :
    extendQ (g.comp f) = (extendQ g).comp (extendQ f) :=
  of_rational_eq fun x => by simp only [extendQ_apply,LinearMap.comp_apply]

theorem realSpace_comap (f : VecQ d →ₗ[ℚ] VecQ e) (U : Submodule ℚ (VecQ e)) :
    realSpace (U.comap f) = (realSpace U).comap (extendQ f) := by
  have aux : ∃ n : ℕ, ∃ A : VecQ e →ₗ[ℚ] VecQ n, U = A.ker := by
    let B := (finBasis ℚ (VecQ e ⧸ U)).equivFun
    refine ⟨_,B.toLinearMap.comp U.mkQ,?_⟩
    ext x
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain ⟨n,A,rfl⟩ := aux
  rw [← LinearMap.ker_comp,realSpace_ker,extendQ_compose,realSpace_ker,LinearMap.ker_comp]

theorem realSpace_map (f : VecQ d →ₗ[ℚ] VecQ e) (U : Submodule ℚ (VecQ d)) :
    realSpace (U.map f) = (realSpace U).map (extendQ f) := by
  apply le_antisymm
  · apply realSpace_le
    rintro y ⟨x,hx,rfl⟩
    exact ⟨realQ x,realSpace_mem hx,extendQ_apply _ _⟩
  rw [Submodule.map_le_iff_le_comap,← realSpace_comap]
  exact realSpace_mono (Submodule.le_comap_map _ _)

theorem realQ_mem_realSpace_iff (U : Submodule ℚ (VecQ d)) (x : VecQ d) :
    realQ x ∈ realSpace U ↔ x ∈ U := by
  refine ⟨fun h => ?_,realSpace_mem⟩
  let V := U ⊔ Submodule.span ℚ ({x} : Set (VecQ d))
  have hV : realSpace V ≤ realSpace U := by
    unfold V
    rw [realSpace_sup]
    apply sup_le le_rfl
    apply realSpace_le
    intro y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have he : realQ (c • x) = (c:ℝ) • realQ x := by
      ext i
      simp [Cyclic.Sharp.Vertical.realQ]
    rw [he]
    exact (realSpace U).smul_mem _ h
  have hd := Submodule.finrank_mono hV
  rw [realSpace_finrank,realSpace_finrank] at hd
  have he : U = V := Submodule.eq_of_le_of_finrank_le le_sup_left hd
  exact he.symm ▸ (show x ∈ V from Submodule.mem_sup_right (Submodule.subset_span (by simp)))

#print axioms realSpace_inf
#print axioms realSpace_comap
#print axioms realSpace_map
#print axioms realQ_mem_realSpace_iff
end Cyclic.Orders.Nil
