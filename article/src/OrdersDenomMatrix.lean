import OrdersDenomMatrixRep
import OrdersCoordDecoder

/-! The weighted representation descends to an embedding of compact
quotients. A single inverse Lipschitz constant suffices for every
decoder and is independent of any period or orbit. -/

noncomputable section
namespace Cyclic.Orders.Nil.Tri
open Finset
open scoped Classical Matrix BigOperators
set_option autoImplicit false
variable {ι : Type} [Fintype ι]

open scoped NNReal
namespace Rep
variable [DecidableEq ι] {d : ℕ} {G : Model d} {w : ι → ℕ} {ρ : Vec d → Matrix ι ι ℝ}
  (h : Rep G w ρ)

def induced : G.Space → h.model.Space :=
  Quotient.lift (fun x : G.Point => h.model.project (h.hom.toFun x))
    (fun _ _ he => h.model.project_eq.mpr
      (h.hom.equiv (QuotientGroup.leftRel_apply.mp he)))

@[simp] theorem induced_project (x : Vec d) :
    h.induced (G.project x) = h.model.project (h.hom.toFun x) := rfl

theorem continuous_induced : Continuous h.induced :=
  (QuotientGroup.isQuotientMap_mk G.lattice).continuous_iff.mpr
    (h.model.project_continuous.comp h.continuous)

theorem injective : Function.Injective h.induced := by
  intro x y he
  obtain ⟨a,rfl⟩ := G.project_surjective x
  obtain ⟨b,rfl⟩ := G.project_surjective y
  exact G.project_eq.mpr ((h.equiv_iff a b).mp (h.model.project_eq.mp he))

theorem inverse_lip :
    ∃ K : ℝ≥0, ∀ x y, G.dist x y ≤ (K:ℝ) * h.model.dist (h.hom.toFun x) (h.hom.toFun y) :=
  h.retraction.inverse_lip

theorem induced_lip :
    ∃ K : ℝ≥0, ∀ x y, dist x y ≤ (K:ℝ) * dist (h.induced x) (h.induced y) := by
  obtain ⟨K,hK⟩ := h.inverse_lip
  refine ⟨K,fun x y => ?_⟩
  obtain ⟨a,rfl⟩ := G.project_surjective x
  obtain ⟨b,rfl⟩ := G.project_surjective y
  exact hK a b

theorem extend_decoder (L : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f, G.Decoder 1 L f →
      ∃ F, h.model.Decoder 1 B F ∧ ∀ x, F (h.hom.toFun x) = f x := by
  obtain ⟨K,hK⟩ := h.inverse_lip
  refine ⟨Real.sqrt 2 * (L*K),by positivity,fun f hf => ?_⟩
  apply h.model.extend_decoder h.hom.toFun f (by positivity) hf.1
  intro x y
  rw [mul_assoc]
  exact (hf.2 x y).trans (mul_le_mul_of_nonneg_left (hK x y) hL)

#print axioms continuous_induced
#print axioms injective
#print axioms inverse_lip
#print axioms extend_decoder
end Rep
end Cyclic.Orders.Nil.Tri
end
