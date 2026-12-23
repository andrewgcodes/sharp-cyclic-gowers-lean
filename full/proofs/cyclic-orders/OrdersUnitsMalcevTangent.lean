import OrdersUnitsMalcevTransport
import OrdersMalcevModel

/-! In an arbitrary smooth chart the tangent vectors of the axes
are the differential applied to the standard basis. This identification
does not require a polynomial law or a bound on the structure constants. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Frame
open scoped ContDiff Manifold
set_option autoImplicit false
variable {d : ℕ} {H E : Type} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace E H]
  (P : Frame d H)
  (hf : ContMDiff 𝓘(ℝ,Vec d) 𝓘(ℝ,E) ∞ P.chart)
  (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Vec d) ∞ P.chart.symm)

include hf in
theorem tangent_eq (i : Fin d) :
    P.tangent (E := E) i = mfderiv 𝓘(ℝ,Vec d) 𝓘(ℝ,E) P.chart 0
      (show TangentSpace 𝓘(ℝ,Vec d) (0 : Vec d) from Nil.axis i 1) := by
  have he : (fun t : ℝ => P.axis i (Multiplicative.ofAdd t)) = P.chart ∘ Nil.axis i :=
    funext fun t => (P.single i t).symm
  have hx : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ,Vec d) (Nil.axis i) 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr (Nil.axis_deriv i).differentiableAt
  have h := mfderiv_comp 0 (g := P.chart) (hf.mdifferentiableAt (by simp)) hx
  rw [Nil.axis_zero] at h
  have he' : mfderiv 𝓘(ℝ) 𝓘(ℝ,Vec d) (Nil.axis i) 0
      (show TangentSpace 𝓘(ℝ) (0:ℝ) from (1:ℝ)) = Nil.axis i 1 := by
    rw [mfderiv_eq_fderiv]
    exact (Nil.axis_deriv i).deriv
  rw [tangent,he,h]
  exact congrArg (fun v : Vec d => mfderiv 𝓘(ℝ,Vec d) 𝓘(ℝ,E) P.chart 0 v) he'

def chartDiff : Vec d ≃ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ,E) H :=
  let φ : Vec d ≃ₘ^∞⟮𝓘(ℝ,Vec d), 𝓘(ℝ,E)⟯ H := ⟨P.chart,hf,hi⟩
  (φ.mfderivToContinuousLinearEquiv (by simp) 0).toLinearEquiv

def tangentBasis : Module.Basis (Fin d) ℝ (GroupLieAlgebra 𝓘(ℝ,E) H) :=
  (Pi.basisFun ℝ (Fin d)).map (P.chartDiff hf hi)

lemma tangentBasis_apply (i : Fin d) : P.tangentBasis hf hi i = P.tangent i := by
  rw [tangentBasis,Module.Basis.map_apply,Pi.basisFun_apply,P.tangent_eq hf]
  have he : (Pi.single i (1:ℝ) : Vec d) = Nil.axis i 1 := by
    funext j
    by_cases h : j = i <;> simp [Nil.axis,h]
  rw [he]
  rfl

include hf hi in
theorem tangent_basis :
    ∃ b : Module.Basis (Fin d) ℝ (GroupLieAlgebra 𝓘(ℝ,E) H), ∀ i, b i = P.tangent i :=
  ⟨P.tangentBasis hf hi,P.tangentBasis_apply hf hi⟩

#print axioms tangent_eq
#print axioms tangent_basis
end Cyclic.Orders.Nil.Malcev.Frame
end
