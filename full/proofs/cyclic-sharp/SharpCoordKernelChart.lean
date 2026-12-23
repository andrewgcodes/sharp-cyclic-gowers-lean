import SharpCoordKernel

/-! The induced map on the real group quotient is a homeomorphism
with the quotient vector space in logarithmic coordinates. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Module Topology
set_option autoImplicit false
variable {d e D : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e} {P : Vec d → Prop}

private theorem same_fibres {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : X → Z} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (he : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ E : Y ≃ₜ Z, ∀ x, E (f x) = g x := by
  let F : C(X,Y) := ⟨f,hf.continuous⟩
  let H : C(X,Z) := ⟨g,hg.continuous⟩
  have hF : IsQuotientMap F := hf
  have hH : IsQuotientMap H := hg
  have hfh : Function.FactorsThrough H F := fun {x y} h => (he x y).mp h
  have hhf : Function.FactorsThrough F H := fun {x y} h => (he x y).mpr h
  let a : C(Y,Z) := hF.lift H hfh
  let b : C(Z,Y) := hH.lift F hhf
  have ha (x : X) : a (f x) = g x := DFunLike.congr_fun (hF.lift_comp H hfh) x
  have hb (x : X) : b (g x) = f x := DFunLike.congr_fun (hH.lift_comp F hhf) x
  have hl : Function.LeftInverse b a := by
    intro y
    obtain ⟨x,rfl⟩ := hf.surjective y
    rw [ha,hb]
  have hr : Function.RightInverse b a := by
    intro y
    obtain ⟨x,rfl⟩ := hg.surjective y
    rw [hb,ha]
  exact ⟨⟨⟨a,b,hl,hr⟩,a.continuous,b.continuous⟩,ha⟩

namespace Filtered
variable (h : Filtered G J φ)

theorem quotient_eq (x y : Vec d) :
    QuotientGroup.mk (s := h.realKernel) (G.ofVec x) = QuotientGroup.mk (G.ofVec y) ↔
      φ x = φ y := by
  rw [QuotientGroup.eq,realKernel,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one,
    groupMap_ofVec,groupMap_ofVec,J.ofVec.injective.eq_iff]

theorem quotient_log (hc : Continuous φ) :
    ∃ E : (G.Point ⧸ h.realKernel) ≃ₜ (Vec d ⧸ (fderiv ℝ φ 0).ker),
      ∀ x, E (QuotientGroup.mk (G.ofVec x)) = Submodule.Quotient.mk (G.log x) := by
  let F : Vec d ≃ₜ G.Point := ⟨G.ofVec,continuous_id,continuous_id⟩
  have hq := (QuotientGroup.isQuotientMap_mk h.realKernel).comp F.isQuotientMap
  let W : Submodule ℝ (Vec d) := (fderiv ℝ φ 0).ker
  have hw := W.isQuotientMap_mkQ.comp G.expHomeo.symm.isQuotientMap
  apply same_fibres hq hw
  intro x y
  change QuotientGroup.mk (s := h.realKernel) (G.ofVec x) = QuotientGroup.mk (G.ofVec y) ↔
    Submodule.Quotient.mk (p := W) (G.log x) = Submodule.Quotient.mk (G.log y)
  rw [h.quotient_eq,Submodule.Quotient.eq]
  change φ x = φ y ↔ fderiv ℝ φ 0 (G.log x-G.log y) = 0
  rw [map_sub,← h.log_map hc,← h.log_map hc,sub_eq_zero,J.log_injective.eq_iff]

end Filtered

theorem KernelModel.quotient_dimension (h : KernelModel G P D) :
    ∃ (K : Subgroup G.Point) (W : Submodule ℝ (Vec d)), K.Normal ∧
      (∀ x, G.ofVec x ∈ K ↔ P x) ∧ (∀ x, P x ↔ G.log x ∈ W) ∧
      finrank ℝ (Vec d ⧸ W) ≤ D ∧
      ∃ E : (G.Point ⧸ K) ≃ₜ (Vec d ⧸ W),
        ∀ x, E (QuotientGroup.mk (G.ofVec x)) = Submodule.Quotient.mk (G.log x) := by
  obtain ⟨e,he,J,_,_,φ,hφ,hc,_,_,hk⟩ := h
  exact ⟨hφ.realKernel,(fderiv ℝ φ 0).ker,hφ.realKernel_normal,
    fun x => (hφ.mem_realKernel x).trans (hk x),
    fun x => (hk x).symm.trans (hφ.kernel_log_iff hc x),
    (codim_ker_le (fderiv ℝ φ 0).toLinearMap).trans he,hφ.quotient_log hc⟩

#print axioms Filtered.quotient_log
#print axioms KernelModel.quotient_dimension
end Cyclic.Sharp.Transfer
