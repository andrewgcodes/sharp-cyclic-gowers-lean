import SharpControlProjectionCond
import SharpControlProjectionPull
import SharpControlSparseChart

/-!
# From a large conditional projection to a covered correlating test

The input is either a factor function satisfying the continuous pairing
identity or the squared mass of the actual conditional expectation.
The latter works with the law pushed forward from the original group,
so no choice of a representative or separate measure identification
is necessary.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse MeasureTheory
open scoped NNReal Matrix ComplexConjugate
set_option autoImplicit false
variable {d e r D : ℕ} {G : Model d} {Y : Model e}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {τ : ι} {C : ι → Matrix κ κ ℚ}
  {μ : Measure G.Space} {ν : Measure Y.Space}
  {q : G.Space → Y.Space} {f : G.Space → ℂ} {g : Y.Space → ℂ} {η : ℝ}

namespace Split
variable (S : Split Y r τ C)
include S

theorem project_test_measures [IsProbabilityMeasure ν]
    (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D)
    (π : G.Hom Y) (hq : Continuous q)
    (hπ : ∀ x, q (G.project x) = Y.project (π.toFun x))
    (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) (hη : 0 < η)
    (hm : η ≤ ∫ y, ‖g y‖^2 ∂ν) (hp : Pairings μ ν q f g) :
    ∃ Ψ : G.Space → ℂ, Continuous Ψ ∧ (∀ x, ‖Ψ x‖ ≤ 1) ∧
      η/2 ≤ ‖∫ x, f x * conj (Ψ x) ∂μ‖ ∧
      (Source.mk d G (fun x => Ψ (G.project x))).Cover D := by
  obtain ⟨h,K,hl,hb',he⟩ := hp.lipschitz_test hg hb hη hm
  exact ⟨h ∘ q,hl.continuous.comp hq,fun x => hb' _,he,S.pullback hd π hπ hl hb'⟩

theorem project_test
    (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D)
    (π : G.Hom Y) (hq : Continuous q)
    (hπ : ∀ x, q (G.project x) = Y.project (π.toFun x))
    (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) (hη : 0 < η)
    (hm : η ≤ ∫ y, ‖g y‖^2 ∂Y.haar)
    (hp : ∀ h : Y.Space → ℂ, Continuous h →
      (∫ x, f x * conj (h (q x)) ∂G.haar) = ∫ y, g y * conj (h y) ∂Y.haar) :
    ∃ Ψ : G.Space → ℂ, Continuous Ψ ∧ (∀ x, ‖Ψ x‖ ≤ 1) ∧
      η/2 ≤ ‖∫ x, f x * conj (Ψ x) ∂G.haar‖ ∧
      (Source.mk d G (fun x => Ψ (G.project x))).Cover D :=
  S.project_test_measures hd π hq hπ hg hb hη hm hp

theorem project_conditional
    (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D)
    (π : G.Hom Y) (hq : Continuous q)
    (hπ : ∀ x, q (G.project x) = Y.project (π.toFun x))
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (hη : 0 < η)
    (hm : η ≤ projectionMass G.haar q f) :
    ∃ Ψ : G.Space → ℂ, Continuous Ψ ∧ (∀ x, ‖Ψ x‖ ≤ 1) ∧
      η/2 ≤ ‖∫ x, f x * conj (Ψ x) ∂G.haar‖ ∧
      (Source.mk d G (fun x => Ψ (G.project x))).Cover D := by
  let _ : IsProbabilityMeasure (G.haar.map q) :=
    Measure.isProbabilityMeasure_map hq.measurable.aemeasurable
  have hp : MeasurePreserving q G.haar (G.haar.map q) := ⟨hq.measurable,rfl⟩
  obtain ⟨h,K,hl,hb',he⟩ := conditional_test hp hf hb hη hm
  exact ⟨h ∘ q,hl.continuous.comp hq,fun x => hb' _,he,S.pullback hd π hπ hl hb'⟩

theorem project_hom
    (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D)
    (π : G.Hom Y) (hπ : Continuous π.toFun)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (hη : 0 < η)
    (hm : η ≤ projectionMass G.haar (quotientMap π) f) :
    ∃ Ψ : G.Space → ℂ, Continuous Ψ ∧ (∀ x, ‖Ψ x‖ ≤ 1) ∧
      η/2 ≤ ‖∫ x, f x * conj (Ψ x) ∂G.haar‖ ∧
      (Source.mk d G (fun x => Ψ (G.project x))).Cover D :=
  S.project_conditional hd π (quotientMap_continuous hπ) (quotientMap_project π) hf hb hη hm

end Split

#print axioms Split.project_test_measures
#print axioms Split.project_test
#print axioms Split.project_conditional
#print axioms Split.project_hom
end Cyclic.Sharp.Transfer
