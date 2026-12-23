import SharpNetworkDichotomyHorizontal

/-! An onto target of larger dimension cannot vanish on the kernel of
a smaller quotient. Its image of this kernel is normal and closed under
all real powers in exponential coordinates. -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Vertical Module
open scoped Classical Matrix
set_option autoImplicit false
variable {d e a b r : ℕ} {G : Model d} {J : Model e} {K : Model a}

namespace Joint

lemma linear_dimension (A : Vec d →ₗ[ℝ] Vec a) (B : Vec d →ₗ[ℝ] Vec e)
    (ha : Function.Surjective A) (hk : B.ker ≤ A.ker) : a ≤ e := by
  have hA := A.finrank_range_add_finrank_ker
  have hB := B.finrank_range_add_finrank_ker
  have h₁ := Submodule.finrank_mono hk
  have h₂ := B.range.finrank_le
  rw [LinearMap.range_eq_top.mpr ha,finrank_top,finrank_fin_fun] at hA
  rw [finrank_fin_fun] at h₂
  omega

lemma dimension (π : G.Hom K) (ψ : G.Hom J)
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun)
    (hs : Function.Surjective π.toFun)
    (hk : ∀ x, ψ.toFun x = 0 → π.toFun x = 0) : a ≤ e := by
  obtain ⟨A,hA,hka,_⟩ := (filtered π).kernel_chart hπ
  obtain ⟨B,_,hkb,_⟩ := (filtered ψ).kernel_chart hψ
  apply linear_dimension A B
  · intro y
    obtain ⟨x,hx⟩ := hs (K.exp y)
    exact ⟨G.log x,by rw [← hA,hx,K.log_exp]⟩
  intro x hx
  have : G.log (G.exp x) ∈ B.ker := by rwa [G.log_exp]
  simpa only [G.log_exp] using (hka _).mp (hk _ ((hkb _).mpr this))

lemma powers (π : G.Hom J) (hπ : Continuous π.toFun) (x : Vec d) (t : ℝ) :
    π.toFun (G.exp (t • G.log x)) = J.exp (t • J.log (π.toFun x)) := by
  obtain ⟨A,hA⟩ := (filtered π).linearize hπ
  apply J.log_injective
  rw [hA,G.log_exp,J.log_exp,map_smul,hA]

lemma onto_group (π : G.Hom J) (hs : Function.Surjective π.toFun) :
    Function.Surjective (filtered π).groupMap := by
  intro y
  obtain ⟨x,hx⟩ := hs (J.ofVec.symm y)
  exact ⟨G.ofVec x,(congrArg J.ofVec hx).trans (J.ofVec.apply_symm_apply _)⟩

lemma onto_vec (π : G.Hom J) (hs : (filtered π).groupMap.range = ⊤) :
    Function.Surjective π.toFun := by
  intro y
  obtain ⟨u,hu⟩ := MonoidHom.range_eq_top.mp hs (J.ofVec y)
  exact ⟨G.ofVec.symm u,J.ofVec.injective hu⟩

def image (π : G.Hom K) (ψ : G.Hom J) : Subgroup K.Point :=
  (filtered ψ).realKernel.map (filtered π).groupMap

variable (π : G.Hom K) (ψ : G.Hom J)

lemma mem_image (y : Vec a) : K.ofVec y ∈ image π ψ ↔ ∃ x, π.toFun x = y ∧ ψ.toFun x = 0 := by
  rw [image,Subgroup.mem_map]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨G.ofVec.symm u,K.ofVec.injective h,hu⟩
  · rintro ⟨x,hx,hz⟩
    exact ⟨G.ofVec x,hz,congrArg K.ofVec hx⟩

lemma image_normal (hs : Function.Surjective π.toFun) : (image π ψ).Normal :=
  (filtered ψ).realKernel_normal.map _ (onto_group π hs)

lemma image_powers (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun)
    (y : Vec a) (hy : K.ofVec y ∈ image π ψ) (t : ℝ) :
    K.ofVec (K.exp (t • K.log y)) ∈ image π ψ := by
  obtain ⟨x,rfl,hx⟩ := (mem_image π ψ y).mp hy
  rw [mem_image]
  refine ⟨G.exp (t • G.log x),powers π hπ x t,?_⟩
  rw [powers ψ hψ,hx,J.log_zero,smul_zero,J.exp_zero]

lemma image_nontrivial (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun)
    (hs : Function.Surjective π.toFun) (he : e < a) : image π ψ ≠ ⊥ := by
  intro h
  apply he.not_ge
  apply dimension π ψ hπ hψ hs
  intro x hx
  have hz := (mem_image π ψ (π.toFun x)).mpr ⟨x,rfl,hx⟩
  rw [h,Subgroup.mem_bot] at hz
  exact K.ofVec.injective hz

#print axioms dimension
#print axioms image_nontrivial
#print axioms image_normal
#print axioms image_powers
end Joint
end Cyclic.Sharp.Obstruction
end
