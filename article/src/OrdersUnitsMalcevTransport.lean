import OrdersUnitsMalcevDefs
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Naturality of Mathlib's invariant vector fields under a smooth
group isomorphism. Pullback commutes with the manifold Lie bracket,
so differentiating at the identity transports the algebra bracket. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Transport
open scoped ContDiff Manifold
open VectorField
set_option autoImplicit false

variable {G H E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H]
  (φ : G ≃* H)
  (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ φ)
  (hi : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ φ.symm)

def diffeo : G ≃ₘ^∞⟮𝓘(ℝ,E), 𝓘(ℝ,F)⟯ H := ⟨φ.toEquiv,hf,hi⟩

def differential : GroupLieAlgebra 𝓘(ℝ,E) G ≃ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ,F) H :=
  ((diffeo φ hf hi).mfderivToContinuousLinearEquiv (by simp) 1).toLinearEquiv

lemma differential_apply (v : GroupLieAlgebra 𝓘(ℝ,E) G) :
    differential φ hf hi v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) φ 1 v := rfl

include hf hi in
lemma invertible (x : G) : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) φ x).IsInvertible :=
  ⟨(diffeo φ hf hi).mfderivToContinuousLinearEquiv (by simp) x,rfl⟩

variable [LieGroup 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,F) ∞ H]

lemma invariant (v : GroupLieAlgebra 𝓘(ℝ,E) G) :
    mpullback 𝓘(ℝ,E) 𝓘(ℝ,F) φ (mulInvariantVectorField (differential φ hf hi v)) =
      mulInvariantVectorField v := by
  funext g
  rw [mpullback_apply,(invertible φ hf hi g).inverse_apply_eq]
  have he : (fun x => φ g * x) ∘ φ = φ ∘ (fun x => g * x) := funext fun x => (map_mul φ g x).symm
  have h : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) ((fun x => φ g * x) ∘ φ) 1 =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (φ ∘ (fun x => g * x)) 1 := by rw [he]
  rw [mfderiv_comp (I' := 𝓘(ℝ,F)) _ mdifferentiableAt_mul_left (hf.mdifferentiableAt (by simp)),
      mfderiv_comp (I' := 𝓘(ℝ,E)) _ (hf.mdifferentiableAt (by simp)) mdifferentiableAt_mul_left,
      map_one,mul_one,mul_one] at h
  exact congrArg (fun l => l v) h

variable [CompleteSpace E]

theorem map_bracket (v w : GroupLieAlgebra 𝓘(ℝ,E) G) :
    differential φ hf hi ⁅v,w⁆ = ⁅differential φ hf hi v,differential φ hf hi w⁆ := by
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by simp; exact WithTop.coe_le_coe.mpr le_top
  have h3 : minSmoothness ℝ 3 ≤ ∞ := by simp; exact WithTop.coe_le_coe.mpr le_top
  let _ : LieGroup 𝓘(ℝ,F) (minSmoothness ℝ 3) H := LieGroup.of_le h3
  let _ : IsManifold 𝓘(ℝ,E) (minSmoothness ℝ 2) G := IsManifold.of_le h2
  let _ : IsManifold 𝓘(ℝ,F) (minSmoothness ℝ 2) H := IsManifold.of_le h2
  have h := mpullback_mlieBracket (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F)) (x₀ := (1:G))
    (mdifferentiableAt_mulInvariantVectorField (differential φ hf hi v))
    (mdifferentiableAt_mulInvariantVectorField (differential φ hf hi w))
    hf.contMDiffAt h2
  rw [invariant φ hf hi,invariant φ hf hi,mpullback_apply,
    (invertible φ hf hi 1).inverse_apply_eq,map_one] at h
  exact h.symm

#print axioms differential
#print axioms invariant
#print axioms map_bracket
end Cyclic.Orders.Nil.Malcev.Transport
end
