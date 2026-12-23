import SharpDescentFibreDefs
import SharpDescentFibreEnvelope
import SharpShortSelectDefs
import SharpCoordDualDefs

/-! Interfaces for passing from a selected second-difference spectrum
to an integrated fourth moment over every annihilating subtorus. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory UnitAddTorus Finset
open scoped Matrix
set_option autoImplicit false

variable {d m t s : ℕ} {M : Mat d m}

def spec (M : Mat d m) (H : Torus t → Ext M → ℂ) (q : Ext M × Ext M) (k : Z t) : ℝ :=
  (mFourierCoeff (fun z => S M H z q) k).re

def avgS (M : Mat d m) (H : Torus t → Ext M → ℂ) (j : Torus s →+ Torus t)
    (q : Ext M × Ext M) : ℝ := (∫ z, S M H (j z) q ∂haar s).re

def moment (M : Mat d m) (H : Torus t → Ext M → ℂ) (j : Torus s →+ Torus t) : ℝ :=
  ∫ z, ∫ ξ, ‖Ext.hat (H (j z)) ξ‖^4 ∂Ext.μ Mᵀ ∂haar s

def kills (W : Finset (Z t)) (j : Torus s →+ Torus t) : Prop :=
  ∀ w ∈ W, ∀ z, mFourier w (j z) = 1

structure Spectrum (M : Mat d m) (H : Torus t → Ext M → ℂ) : Prop where
  nonneg : ∀ q k, 0 ≤ spec M H q k
  joint : ∀ a, Summable (fun i : (Z m × Z m) × Z t => spec M H (qa M a i.1) i.2) ∧
    (∑' i : (Z m × Z m) × Z t, spec M H (qa M a i.1) i.2) ≤ 1
  average : ∀ {s : ℕ} (j : Torus s →+ Torus t), Measurable j →
    ∀ q k, (∀ z, mFourier k (j z) = 1) → spec M H q k ≤ avgS M H j q

def RankStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m t n : ℕ} (M : Mat d m) (H : Torus t → Ext M → ℂ),
    Data H → 2 ≤ n → Spectrum M H →
    eps n ≤ (∫ q, ∑' k, (spec M H q k)^2 ∂(Ext.μ M).prod (Ext.μ M)) →
    ∃ W : Finset (Z t), rank W ≤ C*n^2 ∧
      ∀ {s : ℕ} (j : Torus s →+ Torus t), Measurable j → kills W j →
        eps (C*n) ≤ (∫ q, avgS M H j q ∂(Ext.μ M).prod (Ext.μ M)) ∧
        eps (C*n) ≤ moment M H j

end Cyclic.Sharp.Fibre
