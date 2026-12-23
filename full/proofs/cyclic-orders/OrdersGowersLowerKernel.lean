import OrdersGowersLowerHorizontal
import SharpNetworkDichotomyKernel

/-! The image of the competitor kernel under a surjective target
homomorphism is normal, closed under real powers and nontrivial when
the target dimension is larger. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Joining
open Balance Sharp.Vertical MeasureTheory
open Sharp (Z)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d e a p m r : ℕ} {G : Model d} {K : Model a} {J : Model e}


def groupMap (π : G.Hom J) : G.Point →* J.Point where
  toFun u := J.ofVec (π.toFun (G.ofVec.symm u))
  map_one' := congrArg J.ofVec π.zero
  map_mul' x y := congrArg J.ofVec (π.mul (G.ofVec.symm x) (G.ofVec.symm y))

lemma onto_group (π : G.Hom J) (hs : Function.Surjective π.toFun) :
    Function.Surjective (groupMap π) := by
  intro y
  obtain ⟨x,hx⟩ := hs (J.ofVec.symm y)
  exact ⟨G.ofVec x,(congrArg J.ofVec hx).trans (J.ofVec.apply_symm_apply _)⟩

lemma onto_vec (π : G.Hom J) (hs : (groupMap π).range = ⊤) :
    Function.Surjective π.toFun := by
  intro y
  obtain ⟨u,hu⟩ := MonoidHom.range_eq_top.mp hs (J.ofVec y)
  exact ⟨G.ofVec.symm u,J.ofVec.injective hu⟩

lemma dimension (π : G.Hom K) (ψ : G.Hom J)
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun)
    (hs : Function.Surjective π.toFun)
    (hk : ∀ x, ψ.toFun x = 0 → π.toFun x = 0) : a ≤ e := by
  apply Sharp.Obstruction.Joint.linear_dimension (fderiv ℝ π.toFun 0).toLinearMap
    (fderiv ℝ ψ.toFun 0).toLinearMap
  · intro y
    obtain ⟨x,hx⟩ := hs (K.exp y)
    refine ⟨G.log x,?_⟩
    change fderiv ℝ π.toFun 0 (G.log x) = y
    rw [← π.log_map hπ,hx,K.log_exp]
  intro x hx
  have he : G.log (G.exp x) ∈ (fderiv ℝ ψ.toFun 0).ker := by rwa [G.log_exp]
  have h := (π.kernel_log_iff hπ _).mp (hk _ ((ψ.kernel_log_iff hψ _).mpr he))
  rw [G.log_exp] at h
  exact h

lemma powers (π : G.Hom J) (hπ : Continuous π.toFun) (x : Vec d) (t : ℝ) :
    π.toFun (G.exp (t • G.log x)) = J.exp (t • J.log (π.toFun x)) := by
  rw [π.exp_map hπ,map_smul,π.log_map hπ]

def image (π : G.Hom K) (ψ : G.Hom J) : Subgroup K.Point :=
  (groupMap ψ).ker.map (groupMap π)

variable (π : G.Hom K) (ψ : G.Hom J)

lemma mem_image (y : Vec a) : K.ofVec y ∈ image π ψ ↔ ∃ x, π.toFun x = y ∧ ψ.toFun x = 0 := by
  rw [image,Subgroup.mem_map]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨G.ofVec.symm u,K.ofVec.injective h,hu⟩
  · rintro ⟨x,hx,hz⟩
    exact ⟨G.ofVec x,hz,congrArg K.ofVec hx⟩

lemma image_normal (hs : Function.Surjective π.toFun) : (image π ψ).Normal :=
  (groupMap ψ).normal_ker.map _ (onto_group π hs)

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

end Cyclic.Orders.Nil.Lower.Joining
end
