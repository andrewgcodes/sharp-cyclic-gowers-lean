import OrdersLowerClock

/-! The common clock kernel is the only domain on which the evaluation
map needs to preserve products. A rank comparison on its logarithmic
subspace detects a nonzero element invisible to that evaluation. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Module
open Period (H tick tick_mul)
open scoped Classical
set_option autoImplicit false
open Sharp (Z)
variable {d e m r : ℕ} {G : Model d} {J : Model e}

namespace ClockKernel

theorem dim_bound (U : Submodule ℝ (Vec d))
    (A : Vec d →ₗ[ℝ] Vec (dim m r)) (B : Vec d →ₗ[ℝ] Vec e)
    (ha : ∀ y, ∃ z ∈ U, A z = y)
    (hk : ∀ z ∈ U, B z = 0 → A z = 0) : dim m r ≤ e := by
  let a := A.domRestrict U
  let b := B.domRestrict U
  have hs : Function.Surjective a := by
    intro y
    obtain ⟨z,hz,he⟩ := ha y
    exact ⟨⟨z,hz⟩,he⟩
  have hm : b.ker ≤ a.ker := fun z hz => hk z.val z.property hz
  have h₁ := a.finrank_range_add_finrank_ker
  have h₂ := b.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono hm
  have h₄ := b.range.finrank_le
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_fin_fun] at h₁
  rw [finrank_fin_fun] at h₄
  omega

variable (K : Subgroup G.Point) (U : Submodule ℝ (Vec d))
  (P : K →* (model m r).Point) (v : K →* J.Point)
  (A : Vec d →ₗ[ℝ] Vec (dim m r)) (B : Vec d →ₗ[ℝ] Vec e)

theorem reach (hm : 1 ≤ m) (hr : 1 ≤ r) (he : e < dim m r)
    (hu : ∀ x, G.ofVec x ∈ K ↔ G.log x ∈ U)
    (hp : ∀ x : K, (model m r).log ((model m r).ofVec.symm (P x)) =
      A (G.log (G.ofVec.symm x.val)))
    (hv : ∀ x : K, J.log (J.ofVec.symm (v x)) = B (G.log (G.ofVec.symm x.val)))
    (hs : ∀ y : Vec (dim m r), ∃ x : K, (model m r).Agree 2 ((model m r).ofVec.symm (P x)) y)
    (c : ℝ) : ∃ x : K, P x = (model m r).ofVec (center m r c) ∧ v x = 1 := by
  have ho : Function.Surjective P := by
    apply MonoidHom.range_eq_top.mp
    apply horizontal_top hm hr
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨_,MonoidHom.mem_range.mpr ⟨x,rfl⟩,hx⟩
  have ha : ∀ y, ∃ z ∈ U, A z = y := by
    intro y
    obtain ⟨x,hx⟩ := ho ((model m r).ofVec ((model m r).exp y))
    refine ⟨_,(hu (G.ofVec.symm x.val)).mp x.property,?_⟩
    rw [← hp,hx,Equiv.symm_apply_apply,Model.log_exp]
  let N := v.ker.map P
  have hn : N.Normal := v.normal_ker.map P ho
  have mem (y : Vec (dim m r)) : (model m r).ofVec y ∈ N ↔
      ∃ z ∈ U, A z = (model m r).log y ∧ B z = 0 := by
    unfold N
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x,hx,hxy⟩
      refine ⟨_,(hu (G.ofVec.symm x.val)).mp x.property,?_,?_⟩
      · rw [← hp,hxy,Equiv.symm_apply_apply]
      · rw [← hv,MonoidHom.mem_ker.mp hx]
        exact J.log_zero
    · rintro ⟨z,hz,hy,hb⟩
      let x : K := ⟨G.ofVec (G.exp z),(hu _).mpr (by rw [G.log_exp]; exact hz)⟩
      have hx : G.log (G.ofVec.symm x.val) = z := G.log_exp z
      refine ⟨x,MonoidHom.mem_ker.mpr ?_,?_⟩
      · apply J.ofVec.symm.injective
        apply J.log_injective
        rw [hv,hx,hb]
        exact J.log_zero.symm
      · apply (model m r).ofVec.symm.injective
        apply (model m r).log_injective
        rw [hp,hx,hy,Equiv.symm_apply_apply]
  have hne : N ≠ ⊥ := by
    intro hz
    apply he.not_ge
    refine dim_bound U A B ha fun z hzu hb => ?_
    have hx := (mem ((model m r).exp (A z))).mpr ⟨z,hzu,((model m r).log_exp _).symm,hb⟩
    rw [hz,Subgroup.mem_bot] at hx
    have h0 : (model m r).exp (A z) = 0 := (model m r).ofVec.injective hx
    rw [← (model m r).log_exp (A z),h0,Model.log_zero]
  have hpow (y : Vec (dim m r)) (hy : (model m r).ofVec y ∈ N) (t : ℝ) :
      (model m r).ofVec ((model m r).exp (t • (model m r).log y)) ∈ N := by
    obtain ⟨z,hz,hA,hB⟩ := (mem y).mp hy
    rw [mem,Model.log_exp]
    exact ⟨t • z,U.smul_mem t hz,by rw [map_smul,hA],by rw [map_smul,hB,smul_zero]⟩
  obtain ⟨x,hx,hxc⟩ := Subgroup.mem_map.mp (normal_center hm hr N hne hpow c)
  exact ⟨x,hxc,MonoidHom.mem_ker.mp hx⟩

#print axioms dim_bound
#print axioms reach
end ClockKernel
end Cyclic.Orders.Nil.Lower
end
