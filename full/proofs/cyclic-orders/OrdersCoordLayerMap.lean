import OrdersCoordLayer

/-! Images of rational ideals and filtration layers under a strict
quotient. Strictness gives surjectivity on every real layer, and
extension of scalars reflects equality of rational images. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Cyclic.Sharp.Vertical Module
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ}

theorem realSpace_injective :
    Function.Injective (realSpace (m := d)) := by
  intro U V he
  ext x
  rw [← realQ_mem_realSpace_iff U,← realQ_mem_realSpace_iff V,he]

lemma finrank_image_kernel (f : VecQ d →ₗ[ℚ] VecQ e) (W : Submodule ℚ (VecQ d)) :
    finrank ℚ (W.map f) + finrank ℚ ↥(f.ker ⊓ W) = finrank ℚ W := by
  have h := (f.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq W,Submodule.map_comap_eq,Submodule.range_subtype] at h
  rw [inf_comm f.ker W]
  exact h

lemma codim_map_le_of_surjective {f : VecQ d →ₗ[ℚ] VecQ e}
    (hf : Function.Surjective f) (W : Submodule ℚ (VecQ d)) :
    finrank ℚ (VecQ e ⧸ W.map f) ≤ finrank ℚ (VecQ d ⧸ W) := by
  let A := W.mapQ (W.map f) f (Submodule.le_comap_map _ _)
  apply LinearMap.finrank_le_finrank_of_surjective (f := A)
  intro y
  obtain ⟨z,rfl⟩ := (W.map f).mkQ_surjective y
  obtain ⟨x,rfl⟩ := hf z
  exact ⟨W.mkQ x,rfl⟩

namespace Model
variable {G : Model d} {J : Model e} {π : G.Hom J}

lemma Hom.log_mem_map (π : G.Hom J) (hc : Continuous π.toFun)
    (W : Submodule ℚ (VecQ d)) (y : Vec e) :
    J.log y ∈ realSpace (W.map (π.logQ hc)) ↔
      ∃ x, G.log x ∈ realSpace W ∧ π.toFun x = y := by
  rw [realSpace_map,Submodule.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨G.exp x,by rw [G.log_exp]; exact hx,J.log_injective ?_⟩
    rw [← π.logQ_map hc,G.log_exp,he]
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,hx,π.logQ_map hc x⟩

lemma Hom.ker_logQ_eq (π : G.Hom J) (hc : Continuous π.toFun)
    {W : Submodule ℚ (VecQ d)} (he : ∀ x, π.toFun x = 0 ↔ G.log x ∈ realSpace W) :
    (π.logQ hc).ker = W := by
  apply realSpace_injective
  ext x
  simpa only [G.log_exp] using (π.kernel_iff hc (G.exp x)).symm.trans (he (G.exp x))

lemma Hom.comm (π : G.Hom J) (x y : Vec d) :
    π.toFun (G.comm x y) = J.comm (π.toFun x) (π.toFun y) := by
  simp only [Model.comm,π.mul,π.inv]

namespace Strict
variable (hπ : Strict π)

theorem ideal_map {W : Submodule ℚ (VecQ d)} (hW : G.ideal W) :
    J.ideal (W.map (π.logQ hπ.cont)) := by
  apply ideal_of_log
  · intro x y hx hy
    rw [π.log_mem_map hπ.cont] at hx hy ⊢
    obtain ⟨s,hs,rfl⟩ := hx
    obtain ⟨t,ht,rfl⟩ := hy
    exact ⟨G.mul s t,hW.mul_log hs ht,π.mul _ _⟩
  intro t x hx
  rw [π.log_mem_map hπ.cont] at hx ⊢
  obtain ⟨s,_,rfl⟩ := hπ.onto 1 t (J.level_one t)
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_,hW.conj_log s hy,by rw [π.mul,π.mul,π.inv]⟩

theorem map_layerQ (n : ℕ) :
    (G.layerQ n).map (π.logQ hπ.cont) = J.layerQ n := by
  apply realSpace_injective
  ext y
  have he := π.log_mem_map hπ.cont (G.layerQ n) (J.exp y)
  rw [J.log_exp] at he
  rw [he,J.mem_layerQ,← J.exp_level y n]
  simp only [G.log_mem_layerQ]
  exact ⟨by rintro ⟨x,hx,heq⟩; rw [← heq]; exact π.level n x hx, hπ.onto n _⟩

theorem logQ_surjective : Function.Surjective (π.logQ hπ.cont) := by
  have h := hπ.map_layerQ 1
  rw [layerQ_one,layerQ_one,Submodule.map_top] at h
  exact LinearMap.range_eq_top.mp h

theorem codim_map_le (W : Submodule ℚ (VecQ d)) :
    finrank ℚ (VecQ e ⧸ W.map (π.logQ hπ.cont)) ≤ finrank ℚ (VecQ d ⧸ W) :=
  codim_map_le_of_surjective hπ.logQ_surjective W

include hπ in
theorem layerQ_dim {W : Submodule ℚ (VecQ d)}
    (hker : ∀ x, π.toFun x = 0 ↔ G.log x ∈ realSpace W) (n : ℕ) :
    finrank ℚ (J.layerQ n) + finrank ℚ ↥(W ⊓ G.layerQ n) = finrank ℚ (G.layerQ n) := by
  have h := finrank_image_kernel (π.logQ hπ.cont) (G.layerQ n)
  rw [hπ.map_layerQ,π.ker_logQ_eq hπ.cont hker] at h
  exact h

end Strict
end Model
#print axioms Model.Strict.map_layerQ
#print axioms Model.Strict.ideal_map
#print axioms Model.Strict.codim_map_le
#print axioms Model.Strict.layerQ_dim
end Cyclic.Orders.Nil
